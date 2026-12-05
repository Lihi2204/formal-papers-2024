module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jukka Tuomela, "On the restriction of
   various Laplace operators on submanifolds", arXiv:2405.11562v1,
   https://arxiv.org/abs/2405.11562v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Papers.arxiv_2405_11562.DiffusionOperators.EnergyEstimate
public import Papers.arxiv_2405_11562.DiffusionOperators.NavierStokes
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Immersion
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Flat and Spherical Navier–Stokes Witnesses and Counterexamples

This module provides concrete differential-geometric witnesses on `ℝ²` and `S²` for Section 2.2
("Navier-Stokes equations") of Jukka Tuomela, *On the restriction of various Laplace operators on
submanifolds* (`arXiv:2405.11562`):

* `euclideanRotField`: solid-body rotation `u(x, y) = (-y, x)` on `ℝ²`, solving steady
  Navier–Stokes at `β = 1`, `p = ½ ‖u‖²`, while refuting the unguarded noncompact version of
  item (ii) at `β = -1`, `p = -½ ‖u‖²`.
* `linearTimeVecField`: time-dependent shear flow `u(t, x) = (t, 0)` on `ℝ²`, solving
  time-dependent Navier–Stokes for every `β : ℝ`.
* `sphereRotField`: Killing rotation field on `S²`, separating `Δ_B`, `Δ_H`, and `L` at
  `p₀ = (1, 0, 0)` and establishing sharpness of `|β| ≤ 1` (`∫ ⟨-A_β u, u⟩ dV < 0` for `β > 1`).

## Source correspondence

- `laplace.tex`, Section 2.2 (`\subsection{Navier-Stokes
  equations}`, `\label{ns}`): concrete witnesses and errata counterexample.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function MeasureTheory Metric Module Set TauCeti
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_2405_11562

section ConcreteExamples

private theorem contMDiff_of_contDiff_modelSpace {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (u : F → F) (hu : ContDiff ℝ ∞ u) :
    CMDiff ∞ (T% (fun x : F ↦ ((NormedSpace.fromTangentSpace x).symm (u x) :
      TangentSpace 𝓘(ℝ, F) x))) := by
  have hpair : ContMDiff 𝓘(ℝ, F) (𝓘(ℝ, F).prod 𝓘(ℝ, F)) ∞ (fun x : F ↦ (x, u x)) :=
    contMDiff_id.prodMk hu.contMDiff
  rw [chartedSpaceSelf_prod] at hpair
  exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp hpair).congr fun x ↦ by
    simp only [tangentBundleModelSpaceHomeomorph_coe_symm, TotalSpace.toProd]; rfl

private theorem contMDiff_norm_sq {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {u : (x : M) → TangentSpace I x} (hu : CMDiff ∞ (T% u)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ ‖u y‖ ^ 2) := by
  rw [show (fun y ↦ ‖u y‖ ^ 2) = fun y ↦ ⟪u y, u y⟫_ℝ from
    funext fun y ↦ (real_inner_self_eq_norm_sq _).symm]
  exact fun y ↦ ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun z : M ↦ TangentSpace I z)
    (b := id) (hu y) (hu y)

private theorem curvatureTensor_modelSpace_eq_zero {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [RiemannianBundle (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x)]
    (hcov : ∀ (V : (y : F) → TangentSpace 𝓘(ℝ, F) y) (y : F) (u : F),
      DifferentiableAt ℝ V y →
      tangentSpaceCastModel 𝓘(ℝ, F) y (leviCivitaConnection 𝓘(ℝ, F) F V y
        ((tangentSpaceCastModel 𝓘(ℝ, F) y).symm u)) = fderiv ℝ V y u)
    (x : F) (u v w : TangentSpace 𝓘(ℝ, F) x) :
    (leviCivitaConnection 𝓘(ℝ, F) F).curvatureTensor x u v w = 0 := by
  let cov := leviCivitaConnection 𝓘(ℝ, F) F
  let C (a : F) : (y : F) → TangentSpace 𝓘(ℝ, F) y :=
    fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, F) y).symm a
  have hC_sm : ∀ a, CMDiff ∞ (T% (C a)) := fun a ↦ contMDiff_of_contDiff_modelSpace _ contDiff_const
  have hC_cov : ∀ a (y : F) (z : TangentSpace 𝓘(ℝ, F) y), cov (C a) y z = 0 := fun a y z ↦ by
    have h := hcov (C a) y (tangentSpaceCastModel 𝓘(ℝ, F) y z) (differentiableAt_const a)
    rw [ContinuousLinearEquiv.symm_apply_apply] at h
    have h' := congrArg (tangentSpaceCastModel 𝓘(ℝ, F) y).symm h
    rw [ContinuousLinearEquiv.symm_apply_apply] at h'
    change cov (C a) y z = (tangentSpaceCastModel 𝓘(ℝ, F) y).symm
      ((fderiv ℝ (fun _ : F ↦ a) y) (tangentSpaceCastModel 𝓘(ℝ, F) y z)) at h'
    rw [(hasFDerivAt_const a y).fderiv] at h'; simpa using h'
  have ha : C (tangentSpaceCastModel 𝓘(ℝ, F) x u) x = u :=
    (tangentSpaceCastModel 𝓘(ℝ, F) x).symm_apply_apply u
  have hb : C (tangentSpaceCastModel 𝓘(ℝ, F) x v) x = v :=
    (tangentSpaceCastModel 𝓘(ℝ, F) x).symm_apply_apply v
  have hc : C (tangentSpaceCastModel 𝓘(ℝ, F) x w) x = w :=
    (tangentSpaceCastModel 𝓘(ℝ, F) x).symm_apply_apply w
  rw [← ha, ← hb, ← hc, cov.curvatureTensor_apply x (hC_sm _) (hC_sm _) (hC_sm _),
    curvatureOperator_apply]
  have hz1 : (fun y ↦ cov (C (tangentSpaceCastModel 𝓘(ℝ, F) x w)) y
      (C (tangentSpaceCastModel 𝓘(ℝ, F) x v) y)) = 0 := funext fun y ↦ hC_cov _ y _
  have hz2 : (fun y ↦ cov (C (tangentSpaceCastModel 𝓘(ℝ, F) x w)) y
      (C (tangentSpaceCastModel 𝓘(ℝ, F) x u) y)) = 0 := funext fun y ↦ hC_cov _ y _
  rw [hz1, hz2, cov.isCovariantDerivativeOnUniv.zero]; simp [hC_cov]

/-! #### 1. Euclidean plane `ℝ²` -/

private def J₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ !₂[-x 1, x 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }

private theorem J₂_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : J₂ x 0 = -x 1 := rfl
private theorem J₂_apply_one (x : EuclideanSpace ℝ (Fin 2)) : J₂ x 1 = x 0 := rfl

private theorem J₂_comp_J₂ (x : EuclideanSpace ℝ (Fin 2)) : J₂ (J₂ x) = -x := by
  ext i; fin_cases i <;> simp [J₂_apply_zero, J₂_apply_one]

private theorem inner_J₂_skew (a b : EuclideanSpace ℝ (Fin 2)) : ⟪J₂ a, b⟫_ℝ = -⟪a, J₂ b⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [J₂_apply_zero, J₂_apply_one]

/-- The planar solid-body rotation vector field `u(x, y) = (-y, x)` on `ℝ²`. -/
def euclideanRotField (x : EuclideanSpace ℝ (Fin 2)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x :=
  (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x).symm !₂[-x 1, x 0]

theorem contMDiff_euclideanRotField : CMDiff ∞ (T% euclideanRotField) :=
  contMDiff_of_contDiff_modelSpace (fun x ↦ J₂ x) J₂.contDiff

theorem leviCivitaConnection_euclideanRotField (x : EuclideanSpace ℝ (Fin 2))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :
    leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
        euclideanRotField x v =
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x).symm
        (!₂[-(tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x v) 1,
          (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x v) 0] :
            EuclideanSpace ℝ (Fin 2)) := by
  have h := TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space
    (F := EuclideanSpace ℝ (Fin 2)) (V := euclideanRotField) (x := x)
    J₂.differentiableAt (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x v)
  have h' := congrArg (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x).symm h
  rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply] at h'
  rw [h']; change (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x).symm
    (fderiv ℝ (fun y ↦ J₂ y) x (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x v)) = _
  rw [J₂.hasFDerivAt.fderiv]; rfl

theorem isKillingField_euclideanRotField :
    TauCeti.Manifold.IsKillingField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) euclideanRotField := by
  rw [isKillingField_iff_deformationTensor_eq_zero]
  refine ⟨contMDiff_euclideanRotField, fun x ↦ ?_⟩
  ext v w
  rw [deformationTensor_apply, zero_apply, zero_apply,
    leviCivitaConnection_euclideanRotField, leviCivitaConnection_euclideanRotField,
    TauCeti.Manifold.inner_tangentSpace_vectorSpace,
    TauCeti.Manifold.inner_tangentSpace_vectorSpace]
  have hskew := inner_J₂_skew (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x v)
    (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x w)
  change ⟪J₂ (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x v),
      tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x w⟫_ℝ +
    ⟪tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x v,
      J₂ (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x w)⟫_ℝ = 0
  rw [hskew]; ring

theorem bochnerLaplacian_euclideanRotField (x : EuclideanSpace ℝ (Fin 2)) :
    bochnerLaplacian 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) euclideanRotField x = 0 := by
  let cov := leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
  let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x)
  rw [bochnerLaplacian_eq_sum euclideanRotField x b]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  obtain ⟨V, hV_sm, hV_val⟩ := exists_contMDiff_section_eq
    𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ∞ (b i)
  have hV_diff : DifferentiableAt ℝ V x :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp
      (hV_sm.mdifferentiableAt (by simp))
  have h2 := cov.secondCovariantDerivative_apply cov contMDiff_euclideanRotField x hV_sm (b i)
  let W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun y ↦ tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y (V y)
  have hW_diff : DifferentiableAt ℝ W x := hV_diff
  have hcov_eq : (fun y ↦ cov euclideanRotField y (V y)) =
      fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y).symm (J₂ (W y)) :=
    funext fun y ↦ leviCivitaConnection_euclideanRotField y (V y)
  have hd1 : fderiv ℝ (fun y ↦ J₂ (W y)) x
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x (b i)) =
      J₂ (fderiv ℝ W x
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x (b i))) := by
    simpa [Function.comp_def] using
      DFunLike.congr_fun (J₂.hasFDerivAt.comp x hW_diff.hasFDerivAt).fderiv
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x (b i))
  have hlhs : cov (fun y ↦ cov euclideanRotField y (V y)) x (b i) =
      cov euclideanRotField x (cov V x (b i)) := by
    have hc1 := TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space
      (F := EuclideanSpace ℝ (Fin 2)) (V := fun y ↦ cov euclideanRotField y (V y))
      (x := x) (by rw [hcov_eq]; exact J₂.differentiableAt.comp x hW_diff)
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x (b i))
    have hc2 := TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space
      (F := EuclideanSpace ℝ (Fin 2)) (V := V) (x := x) hV_diff
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x (b i))
    have h1' := congrArg (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x).symm hc1
    have h2' := congrArg (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x).symm hc2
    rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply] at h1' h2'
    rw [h1', hcov_eq]
    change (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x).symm
      (fderiv ℝ (fun y ↦ J₂ (W y)) x
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x (b i))) = _
    rw [hd1, leviCivitaConnection_euclideanRotField, h2']; rfl
  rw [hV_val, hlhs, sub_self] at h2; exact h2

private theorem curvatureTensor_euclidean2 (x : EuclideanSpace ℝ (Fin 2)) :
    (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2))).curvatureTensor x = 0 := by
  ext a c v
  exact curvatureTensor_modelSpace_eq_zero
    (fun V y u hV ↦ TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space hV u) x a c v

theorem isHarmonicField_euclideanRotField {l : ℕ}
    (o : TauCeti.Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2)) (Fin 2))
    (h1l : 1 + l = 2) :
    IsHarmonicField o h1l euclideanRotField := by
  refine ⟨contMDiff_euclideanRotField, fun x ↦ ?_⟩
  rw [hodgeLaplacianVec_eq_bochnerLaplacian_of_curvatureTensor_eq_zero o h1l
    curvatureTensor_euclidean2 contMDiff_euclideanRotField x, bochnerLaplacian_euclideanRotField]

/-- `euclideanRotField` solves steady Navier–Stokes on `ℝ²` for `β = 1` and `p = ½ ‖u‖²`. -/
theorem isSteadyNavierStokesSol_one_euclideanRotField :
    IsSteadyNavierStokesSol 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1 euclideanRotField
      (fun y ↦ (1 / 2 : ℝ) * ‖euclideanRotField y‖ ^ 2) :=
  isKillingField_isSteadyNavierStokesSol isKillingField_euclideanRotField

/-- **Counterexample to item (ii) without closedness/compactness**: on `ℝ²`, `euclideanRotField`
is smooth, divergence-free, and Hodge-harmonic (`Δ_H u = 0`), yet fails the `β = -1` steady
Navier–Stokes equation with `p = -½ ‖u‖²`. -/
theorem not_isSteadyNavierStokesSol_neg_one_euclideanRotField :
    ¬ IsSteadyNavierStokesSol 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (-1) euclideanRotField
        (fun y ↦ -(1 / 2 : ℝ) * ‖euclideanRotField y‖ ^ 2) := by
  intro hsol
  let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let tx₀ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x₀ :=
    (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x₀).symm x₀
  have hnx : ‖x₀‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; norm_num [x₀]
  have hx₀_norm : ‖tx₀‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, TauCeti.Manifold.inner_tangentSpace_vectorSpace]
    change ⟪x₀, x₀⟫_ℝ = 1
    rw [real_inner_self_eq_norm_sq, hnx]
  have hm := congrArg (fun v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x₀ ↦ ⟪v, tx₀⟫_ℝ)
    (hsol.momentum x₀)
  have hricci : ricciOp 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) euclideanRotField x₀ = 0 := by
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [inner_ricciOp,
      (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2))).ricciTensor_eq_sum_inner x₀
        (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x₀)) _ w,
      curvatureTensor_euclidean2]
    simp
  have hA : unifiedDiffusion 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (-1) euclideanRotField x₀ = 0 := by
    rw [unifiedDiffusion_def, neg_one_smul, bochnerLaplacian_euclideanRotField, hricci, neg_zero,
      add_zero]
  have hcov : (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
      euclideanRotField x₀ (euclideanRotField x₀) = -tx₀ := by
    rw [leviCivitaConnection_euclideanRotField]
    change (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x₀).symm (J₂ (J₂ x₀)) = -tx₀
    rw [J₂_comp_J₂]; rfl
  have hnorm : (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(1 / 2 : ℝ) * ‖euclideanRotField y‖ ^ 2) =
      (-(1 / 2 : ℝ)) • fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 := by
    funext y; simp only [Pi.smul_apply, smul_eq_mul]
    have hny : ‖euclideanRotField y‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      change ⟪J₂ y, J₂ y⟫_ℝ = _
      rw [inner_J₂_skew, J₂_comp_J₂, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq]
    rw [hny]
  have hgrad : ⟪TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun y ↦ -(1 / 2 : ℝ) * ‖euclideanRotField y‖ ^ 2) x₀, tx₀⟫_ℝ = -1 := by
    rw [TauCeti.Manifold.inner_mgradient, hnorm, mvfderiv_const_smul_field _ x₀ (-(1 / 2 : ℝ)),
      smul_apply, smul_eq_mul, ← TauCeti.Manifold.inner_mgradient,
      TauCeti.Manifold.mgradient_norm_sq_model_space,
      TauCeti.Manifold.inner_tangentSpace_vectorSpace]
    change -(1 / 2 : ℝ) * ⟪(2 : ℕ) • x₀, x₀⟫_ℝ = -1
    rw [two_smul, inner_add_left, real_inner_self_eq_norm_sq, hnx]; norm_num
  rw [hA, neg_zero, zero_add, hcov, inner_zero_left, inner_add_left, hgrad, inner_neg_left,
    real_inner_self_eq_norm_sq, hx₀_norm] at hm
  norm_num at hm

/-- Time-dependent planar shear flow `u(t, x) = (t, 0)` on `ℝ²`. -/
def linearTimeVecField (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x :=
  (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x).symm
    (t • (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)))

/-- `linearTimeVecField` solves the time-dependent Navier–Stokes equations on `ℝ²` for all `β : ℝ`
with pressure `p(t, x) = -x₀`. -/
theorem isNavierStokesSol_linearTimeVecField (β : ℝ) :
    IsNavierStokesSol 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) β linearTimeVecField
      (fun _ x ↦ -x 0) := by
  have hsm : ∀ t, CMDiff ∞ (T% (linearTimeVecField t)) := fun t ↦
    contMDiff_of_contDiff_modelSpace (F := EuclideanSpace ℝ (Fin 2))
      (fun _ ↦ t • (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))) contDiff_const
  have hcov0 : ∀ t (y : EuclideanSpace ℝ (Fin 2))
      (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y),
      leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
        (linearTimeVecField t) y v = 0 := fun t y v ↦ by
    have h := TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space
      (F := EuclideanSpace ℝ (Fin 2)) (V := linearTimeVecField t) (x := y)
      (differentiableAt_const _) (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y v)
    have h' := congrArg (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y).symm h
    rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply] at h'
    change leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
        (linearTimeVecField t) y v =
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y).symm
        ((fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦
          t • (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))) y)
          (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y v)) at h'
    rw [(hasFDerivAt_const _ y).fderiv] at h'; simpa using h'
  have hdt_has : ∀ t x, HasDerivAt (fun s ↦ linearTimeVecField s x)
      ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x).symm
        (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))) t := fun t x ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s • (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)))
        (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) t := by
      simpa using (hasDerivAt_id t).smul_const (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))
    exact (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      x).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h1
  refine ⟨hsm, fun t x ↦ (hdt_has t x).differentiableAt, fun t x ↦ ?_, fun t x ↦ ?_⟩
  · have hpar : IsParallelField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (linearTimeVecField t) :=
      ⟨hsm t, fun y ↦ by ext v; exact hcov0 t y v⟩
    have hA : unifiedDiffusion 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) β (linearTimeVecField t) x = 0 := by
      rw [unifiedDiffusion_def, hpar.bochnerLaplacian_eq_zero x, zero_add]
      exact ext_inner_right ℝ fun w ↦ by
        rw [real_inner_smul_left, inner_ricciOp,
          (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            (EuclideanSpace ℝ (Fin 2))).ricciTensor_eq_sum_inner x
            (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x)) _ w,
          curvatureTensor_euclidean2]
        simp
    have hgrad : TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ -y 0) x =
        -((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x).symm
          (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))) := by
      refine ext_inner_right ℝ fun v ↦ ?_
      rw [TauCeti.Manifold.inner_mgradient, mvfderiv_eq_fderiv]
      have hfn : (fun y : EuclideanSpace ℝ (Fin 2) ↦ -y 0) =
          -(innerSL ℝ (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))) := by
        ext y; simp [PiLp.inner_apply, Fin.sum_univ_two]
      rw [hfn, (innerSL ℝ (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))).hasFDerivAt.neg.fderiv]
      change -(inner ℝ (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))
        (NormedSpace.fromTangentSpace x v)) = inner ℝ
          (-((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x).symm
            (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)))) v
      rw [inner_neg_left, TauCeti.Manifold.inner_tangentSpace_vectorSpace]; rfl
    rw [(hdt_has t x).deriv, hA, sub_zero, hcov0 t x _, add_zero, hgrad, add_neg_cancel]
  · rw [TauCeti.Manifold.divergence_eq_sum_inner 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) _ x
      (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x))]
    simp [hcov0 t x]

/-! #### 2. Unit sphere `S²` -/

private instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

private def J₃ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ !₂[-x 1, x 0, 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }

private theorem J₃_apply (x : EuclideanSpace ℝ (Fin 3)) : J₃ x = !₂[-x 1, x 0, 0] := rfl

private theorem inner_J₃_self (x : EuclideanSpace ℝ (Fin 3)) : ⟪x, J₃ x⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [J₃_apply]; ring

private theorem inner_J₃_skew (a b : EuclideanSpace ℝ (Fin 3)) :
    ⟪J₃ a, b⟫_ℝ = -⟪a, J₃ b⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  simp [J₃_apply]

/-- The Killing rotation field `u(x, y, z) = (-y, x, 0)` on the round unit two-sphere `S²`. -/
def sphereRotField (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : TangentSpace (𝓡 2) p :=
  (TauCeti.sphereTangentEquiv p).symm
    ⟨!₂[-(p : EuclideanSpace ℝ (Fin 3)) 1, (p : EuclideanSpace ℝ (Fin 3)) 0, 0],
      Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        (by simpa [J₃_apply] using inner_J₃_self p)⟩

theorem mvfderiv_coe_sphereRotField (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    mvfderiv (𝓡 2) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
        p (sphereRotField p) =
      !₂[-(p : EuclideanSpace ℝ (Fin 3)) 1, (p : EuclideanSpace ℝ (Fin 3)) 0, 0] := by
  rw [mvfderiv_apply_eq_mfderiv_apply, ← TauCeti.coe_sphereTangentEquiv_apply, sphereRotField,
    LinearIsometryEquiv.apply_symm_apply]

theorem contMDiff_sphereRotField :
    ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (T% sphereRotField) := by
  let E₃ := EuclideanSpace ℝ (Fin 3); let S2 := sphere (0 : E₃) 1
  let e₀ : E₃ := !₂[1, 0, 0]; let e₁ : E₃ := !₂[0, 1, 0]
  let h₀ : S2 → ℝ := fun q ↦ ⟪e₀, (q : E₃)⟫_ℝ; let h₁ : S2 → ℝ := fun q ↦ ⟪e₁, (q : E₃)⟫_ℝ
  have hcoe : ContMDiff (𝓡 2) 𝓘(ℝ, E₃) ∞ ((↑) : S2 → E₃) :=
    (contMDiff_coe_sphere (E := E₃) (n := 2) (m := ω)).of_le le_top
  have hh₀ : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ h₀ :=
    (innerSL ℝ e₀).contDiff.contMDiff.comp hcoe
  have hh₁ : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ h₁ :=
    (innerSL ℝ e₁).contDiff.contMDiff.comp hcoe
  have heq : sphereRotField = fun p : S2 ↦
      h₀ p • TauCeti.Manifold.mgradient (𝓡 2) h₁ p -
        h₁ p • TauCeti.Manifold.mgradient (𝓡 2) h₀ p := by
    funext p; apply _root_.injective_mvfderiv_subtypeVal_sphere p
    rw [map_sub, map_smul, map_smul, mvfderiv_coe_sphereRotField,
      TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere e₀ p,
      TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere e₁ p]
    have he0 : ⟪e₀, (p : E₃)⟫_ℝ = (p : E₃).ofLp 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [e₀]
    have he1 : ⟪e₁, (p : E₃)⟫_ℝ = (p : E₃).ofLp 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [e₁]
    have hsub (a b : E₃) (c : ℝ) (j : Fin 3) : (a - c • b).ofLp j = a.ofLp j - c * b.ofLp j := rfl
    have hcomb (a b : E₃) (c d : ℝ) (j : Fin 3) :
        (c • a - d • b).ofLp j = c * a.ofLp j - d * b.ofLp j := rfl
    refine PiLp.ext fun i ↦ ?_
    change !₂[-(p : E₃).ofLp 1, (p : E₃).ofLp 0, 0].ofLp i =
      (⟪e₀, (p : E₃)⟫_ℝ • (e₁ - ⟪e₁, (p : E₃)⟫_ℝ • (p : E₃)) -
        ⟪e₁, (p : E₃)⟫_ℝ • (e₀ - ⟪e₀, (p : E₃)⟫_ℝ • (p : E₃))).ofLp i
    rw [hcomb, hsub, hsub, he0, he1]
    fin_cases i <;> simp [e₀, e₁] <;> ring
  rw [heq]
  exact (hh₀.smul_section (TauCeti.Manifold.contMDiff_mgradient hh₁)).sub_section
    (hh₁.smul_section (TauCeti.Manifold.contMDiff_mgradient hh₀))

theorem deformationTensor_sphereRotField (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    deformationTensor (𝓡 2) sphereRotField p = 0 := by
  let E₃ := EuclideanSpace ℝ (Fin 3); let S2 := sphere (0 : E₃) 1
  let ι : S2 → E₃ := (↑)
  ext v w; rw [deformationTensor_apply, zero_apply, zero_apply]
  obtain ⟨V, hV_sm, hV_val⟩ := exists_contMDiff_section_eq (𝓡 2) (EuclideanSpace ℝ (Fin 2)) ∞ v
  obtain ⟨W, hW_sm, hW_val⟩ := exists_contMDiff_section_eq (𝓡 2) (EuclideanSpace ℝ (Fin 2)) ∞ w
  have hg : ∀ (y : S2) (a c : TangentSpace (𝓡 2) y),
      inner ℝ a c = inner ℝ (mvfderiv (𝓡 2) ι y a) (mvfderiv (𝓡 2) ι y c) :=
    fun y a c ↦ TauCeti.inner_tangentSpace_sphere (E := E₃) (n := 2) y a c
  have h1 := (isLeviCivitaConnection_leviCivitaConnection (I := 𝓡 2)).inner_apply_eq_inner_mvfderiv
    (contMDiff_coe_sphere (E := E₃) (n := 2) (m := 2) p) hg
    (hV_sm.mdifferentiableAt (by simp))
    (contMDiff_sphereRotField.mdifferentiable (by simp) p) w
  have h2 := (isLeviCivitaConnection_leviCivitaConnection (I := 𝓡 2)).inner_apply_eq_inner_mvfderiv
    (contMDiff_coe_sphere (E := E₃) (n := 2) (m := 2) p) hg
    (hW_sm.mdifferentiableAt (by simp))
    (contMDiff_sphereRotField.mdifferentiable (by simp) p) v
  have hmap : (fun y : S2 ↦ mvfderiv (𝓡 2) ι y (sphereRotField y)) = J₃ ∘ ι :=
    funext fun y ↦ by rw [mvfderiv_coe_sphereRotField]; rfl
  have hcomp : ∀ z : TangentSpace (𝓡 2) p,
      mvfderiv (𝓡 2) (fun y : S2 ↦ mvfderiv (𝓡 2) ι y (sphereRotField y)) p z =
        J₃ (mvfderiv (𝓡 2) ι p z) := fun z ↦ by
    rw [hmap, J₃.mvfderiv_comp_apply
      ((contMDiff_coe_sphere (E := E₃) (n := 2) (m := 1) p).mdifferentiableAt one_ne_zero)]
  rw [hV_val, hcomp] at h1; rw [hW_val, hcomp] at h2
  have h1' : ⟪(leviCivitaConnection (𝓡 2) S2) sphereRotField p v, w⟫_ℝ =
      ⟪J₃ (mvfderiv (𝓡 2) ι p v), mvfderiv (𝓡 2) ι p w⟫_ℝ := h1
  have h2' : ⟪(leviCivitaConnection (𝓡 2) S2) sphereRotField p w, v⟫_ℝ =
      ⟪J₃ (mvfderiv (𝓡 2) ι p w), mvfderiv (𝓡 2) ι p v⟫_ℝ := h2
  have hcomm := real_inner_comm v ((leviCivitaConnection (𝓡 2) S2) sphereRotField p w)
  change ⟪(leviCivitaConnection (𝓡 2) S2) sphereRotField p v, w⟫_ℝ +
    ⟪v, (leviCivitaConnection (𝓡 2) S2) sphereRotField p w⟫_ℝ = 0
  rw [h1', ← hcomm, h2', inner_J₃_skew, real_inner_comm (J₃ _), neg_add_cancel]

theorem isKillingField_sphereRotField :
    TauCeti.Manifold.IsKillingField (𝓡 2) sphereRotField :=
  isKillingField_iff_deformationTensor_eq_zero.mpr
    ⟨contMDiff_sphereRotField, deformationTensor_sphereRotField⟩

theorem isSteadyNavierStokesSol_one_sphereRotField :
    IsSteadyNavierStokesSol (𝓡 2) 1 sphereRotField
      (fun y ↦ (1 / 2 : ℝ) * ‖sphereRotField y‖ ^ 2) :=
  isKillingField_isSteadyNavierStokesSol isKillingField_sphereRotField

/-- On the round unit `2`-sphere `S²`, the Ricci operator is the identity (`Ri(u) = u`). -/
@[simp]
theorem ricciOp_sphere (u : (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → TangentSpace (𝓡 2) p)
    (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ricciOp (𝓡 2) u p = u p := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_ricciOp, TauCeti.ricciTensor_sphere]
  norm_num

theorem bochnerLaplacian_sphereRotField (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    bochnerLaplacian (𝓡 2) sphereRotField p = -sphereRotField p := by
  have hL := isKillingField_symmetricLaplacian_eq_zero isKillingField_sphereRotField p
  have hu := unifiedDiffusion_one_eq_symmetricLaplacian_of_divergence_eq_zero
    contMDiff_sphereRotField (isKillingField_divergence_eq_zero isKillingField_sphereRotField) p
  rw [unifiedDiffusion_def, one_smul, ricciOp_sphere, hL] at hu
  exact eq_neg_of_add_eq_zero_left hu

theorem hodgeLaplacianVec_sphereRotField
    (o : TauCeti.Manifold.Orientation (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (Fin 2))
    (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    hodgeLaplacianVec o (rfl : 1 + 1 = 2) sphereRotField p =
      -(2 : ℝ) • sphereRotField p := by
  calc hodgeLaplacianVec o (rfl : 1 + 1 = 2) sphereRotField p
      = bochnerLaplacian (𝓡 2) sphereRotField p - ricciOp (𝓡 2) sphereRotField p :=
        hodgeLaplacianVec_eq_bochnerLaplacian_sub_ricciOp o (rfl : 1 + 1 = 2)
          contMDiff_sphereRotField p
    _ = -sphereRotField p - sphereRotField p := by
        rw [bochnerLaplacian_sphereRotField, ricciOp_sphere]
    _ = -(2 : ℝ) • sphereRotField p := by module

theorem unifiedDiffusion_sphereRotField (β : ℝ) (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    unifiedDiffusion (𝓡 2) β sphereRotField p = (β - 1) • sphereRotField p := by
  rw [unifiedDiffusion_def, bochnerLaplacian_sphereRotField, ricciOp_sphere]
  module

theorem norm_sphereRotField_p0 :
    let p₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨!₂[1, 0, 0], by
        rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_three]
        norm_num⟩
    ‖sphereRotField p₀‖ = 1 := by
  intro p₀; rw [TauCeti.norm_tangentSpace_sphere, mvfderiv_coe_sphereRotField]
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  norm_num [p₀]

/-- On `S²`, `sphereRotField` separates `Δ_B`, `Δ_H`, and `L` at `p₀ = (1, 0, 0)`. -/
theorem sphereRotField_separates_operators
    (o : TauCeti.Manifold.Orientation (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (Fin 2)) :
    let p₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨!₂[1, 0, 0], by
        rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_three]
        norm_num⟩
    bochnerLaplacian (𝓡 2) sphereRotField p₀ ≠
        hodgeLaplacianVec o (rfl : 1 + 1 = 2) sphereRotField p₀ ∧
      symmetricLaplacian (𝓡 2) sphereRotField p₀ ≠ bochnerLaplacian (𝓡 2) sphereRotField p₀ ∧
      symmetricLaplacian (𝓡 2) sphereRotField p₀ ≠
        hodgeLaplacianVec o (rfl : 1 + 1 = 2) sphereRotField p₀ := by
  intro p₀
  have hne : sphereRotField p₀ ≠ 0 := by
    intro h0; have h1 := norm_sphereRotField_p0
    change ‖sphereRotField p₀‖ = 1 at h1; rw [h0, norm_zero] at h1; norm_num at h1
  rw [bochnerLaplacian_sphereRotField, hodgeLaplacianVec_sphereRotField o,
    isKillingField_symmetricLaplacian_eq_zero isKillingField_sphereRotField p₀]
  refine ⟨fun h ↦ hne ?_, fun h ↦ hne ?_, fun h ↦ hne ?_⟩
  · calc sphereRotField p₀ = (-sphereRotField p₀) - (-(2 : ℝ) • sphereRotField p₀) := by module
      _ = 0 := by rw [h, sub_self]
  · simpa using neg_eq_zero.mp h.symm
  · have h2 : (2 : ℝ) • sphereRotField p₀ = 0 := by
      have := congrArg Neg.neg h.symm; simpa using this
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **Sharpness of `|β| ≤ 1`**: on `S²`, for every `β > 1`, `sphereRotField` is smooth and
divergence-free yet satisfies `∫ ⟨-A_β u, u⟩ dV < 0`. -/
theorem integral_inner_neg_unifiedDiffusion_sphereRotField_lt_zero (β : ℝ) (hβ : 1 < β) :
    let _ : MeasurableSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := borel _
    let _ : BorelSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := ⟨rfl⟩
    ∫ p, ⟪-unifiedDiffusion (𝓡 2) β sphereRotField p, sphereRotField p⟫_ℝ
      ∂riemannianVolume (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) < 0 := by
  intro m hm
  let f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ := fun p ↦ (β - 1) * ‖sphereRotField p‖ ^ 2
  have hf_eq : (fun p ↦ ⟪-unifiedDiffusion (𝓡 2) β sphereRotField p, sphereRotField p⟫_ℝ) =
      fun p ↦ -f p := by
    funext p; rw [unifiedDiffusion_sphereRotField, inner_neg_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
  have hf_cont : Continuous f := continuous_const.mul ((contMDiff_norm_sq
    contMDiff_sphereRotField).continuous)
  have hf_nonneg : ∀ p, 0 ≤ f p := fun p ↦ mul_nonneg (sub_nonneg.mpr hβ.le) (sq_nonneg _)
  let p₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨!₂[1, 0, 0], by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_three]; norm_num⟩
  have hf_pos : 0 < f p₀ := by
    change 0 < (β - 1) * ‖sphereRotField p₀‖ ^ 2
    have hn : ‖sphereRotField p₀‖ = 1 := norm_sphereRotField_p0
    rw [hn, one_pow, mul_one]; exact sub_pos.mpr hβ
  rw [hf_eq, integral_neg, neg_lt_zero]
  exact hf_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (HasCompactSupport.of_compactSpace f) hf_nonneg hf_pos.ne'

end ConcreteExamples

end Papers.arxiv_2405_11562
