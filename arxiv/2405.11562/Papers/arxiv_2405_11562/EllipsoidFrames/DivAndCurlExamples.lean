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

public import Papers.arxiv_2405_11562.EllipsoidFrames
public import Papers.arxiv_2405_11562.SurfaceVorticity

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian

/-!
# Biaxial Ellipsoid Principal Symbol, Divergence-Free, and Decoupled Curl Examples

Formalization (in Lean under standard Lean axioms) of the biaxial ellipsoid frame identities,
spherical coordinate differential pushforwards, Section 3 leading second-order symbol of `c_j`, and
Section 4 divergence-free and decoupled curl PDE examples from Jukka Tuomela, *"On the restriction
of various Laplace operators on submanifolds"* (`arXiv:2405.11562v1`):

1. **Ambient flatness and adapted-frame vanishing**: `contMDiff_of_contDiff_ambient`,
   `curvatureTensor_ellipsoidAmbient`, `ellipsoid_curvatureForm_zero`,
   `ellipsoid_gamma_one_eq_zero`, `ellipsoid_gamma_two_eq_zero`, `ellipsoid_alpha_zero_eq_zero`,
   `ellipsoid_t12_eq_zero`, `ellipsoidCoordFrameKehys_eq`, `ellipsoid_frameCoeffs_sphericalMap`,
   and `mvfderiv_sphericalMap_b`.
2. **Section 4 divergence-free surface and ambient examples** (`laplace.tex`, lines 425–431):
   `ellipsoid_divFree_surface_example`, `ellipsoid_divFree_ambient_pde`,
   `ellipsoid_divFree_ambient_pde_on_surface`, and `ellipsoid_divFree_ambient_pde_counterexample`.
3. **Section 4 decoupled curl PDE system** (`laplace.tex`, lines 530–538):
   `ellipsoid_curl_normalDeriv_pde_at_sphericalMap` and `ellipsoid_curl_decoupled_pde`.
4. **Section 3 leading second-order symbol of `c_j`** (`laplace.tex`, lines 316–322):
   `ellipsoid_principalSymbol_c_eq`, `ellipsoid_hessian_sum_eq_principalSymbol`, and
   `ellipsoid_c_testFunction_principalSymbol`.

## Source correspondence

- `laplace.tex`, Section 3 (`\label{esim}`, `\label{kehys}`,
  lines 272–322) and Section 4 (lines 425–431 and 530–538).

## Formalization notes

- Section 4 (`laplace.tex`, line 430, `arXiv:2405.11562v1`): omits the `y₃` factor in the
  denominator of the right-hand side `((a² - 1) cos(y₂) y₂) / (y₃ λ³)` of the ambient `div(u) = 0`
  PDE, agreeing with the printed expression at `y₃ = 1` along `M`, and refuted away from `M`
  (`a = 2, y = (0, π / 4, 2)`) by `ellipsoid_divFree_ambient_pde_counterexample`.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Metric Module Set TauCeti
  TauCeti.Manifold VectorField
open PaperLib.Geometry.Riemannian
open scoped ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace TauCeti Topology

noncomputable section

namespace Papers.arxiv_2405_11562

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### 1. Ambient Flatness, Ellipsoid Frame Vanishing, and Spherical Differentials -/

section FrameAndSphericalHelpers

/-- Lift a smooth map `u : EllipsoidAmbient → EllipsoidAmbient` to a smooth ambient vector field.
-/
theorem contMDiff_of_contDiff_ambient {u : EllipsoidAmbient → EllipsoidAmbient}
    (hu : ContDiff ℝ ∞ u) :
    ContMDiff 𝓘(ℝ, EllipsoidAmbient) 𝓘(ℝ, EllipsoidAmbient).tangent ∞
      (T% (fun x : EllipsoidAmbient ↦
        ((tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) x).symm (u x) :
          TangentSpace 𝓘(ℝ, EllipsoidAmbient) x))) := by
  have hpair : ContMDiff 𝓘(ℝ, EllipsoidAmbient)
      (𝓘(ℝ, EllipsoidAmbient).prod 𝓘(ℝ, EllipsoidAmbient)) ∞ (fun x ↦ (x, u x)) :=
    contMDiff_id.prodMk hu.contMDiff
  rw [chartedSpaceSelf_prod] at hpair
  exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp hpair).congr fun x ↦ by
    simp only [tangentBundleModelSpaceHomeomorph_coe_symm, TotalSpace.toProd]; rfl

private lemma hessian_ambient_eq_fderiv {φ : EllipsoidAmbient → ℝ} {x : EllipsoidAmbient}
    (hφ : ContDiffAt ℝ 2 φ x) (v w : TangentSpace 𝓘(ℝ, EllipsoidAmbient) x) :
    hessian 𝓘(ℝ, EllipsoidAmbient) φ x v w =
      fderiv ℝ (fderiv ℝ φ) x (tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) x v)
        (tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) x w) := by
  have hgrad : DifferentiableAt ℝ (gradient φ) x := by
    have hD : DifferentiableAt ℝ (fderiv ℝ φ) x :=
      (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    have hdual : gradient φ = (InnerProductSpace.toDual ℝ EllipsoidAmbient).symm ∘ fderiv ℝ φ := by
      funext z; simp [gradient]
    rw [hdual]
    exact (InnerProductSpace.toDual ℝ EllipsoidAmbient).symm.differentiableAt.comp x hD
  rw [TauCeti.Manifold.hessian_eq_iteratedFDeriv_model_space hgrad v w,
    iteratedFDeriv_two_apply]
  rfl

private lemma fderiv_comp_second_of_fderiv_eq_zero {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {ψ : E → F} {φ : F → ℝ} {y : E}
    (hψ : ContDiffAt ℝ 2 ψ y) (hφ : ContDiffAt ℝ 2 φ (ψ y))
    (hdφ : fderiv ℝ φ (ψ y) = 0) (v w : E) :
    fderiv ℝ (fun z ↦ fderiv ℝ (φ ∘ ψ) z w) y v =
      fderiv ℝ (fderiv ℝ φ) (ψ y) (fderiv ℝ ψ y v) (fderiv ℝ ψ y w) := by
  have hdφ_diff : DifferentiableAt ℝ (fderiv ℝ φ) (ψ y) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hdψ_diff : DifferentiableAt ℝ (fderiv ℝ ψ) y :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hψ_diff : DifferentiableAt ℝ ψ y := hψ.differentiableAt (by norm_num)
  have hψ_cont : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ ψ z :=
    (hψ.eventually (by norm_num)).mono fun z hz ↦ hz.differentiableAt (by norm_num)
  have hφ_cont : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ φ (ψ z) :=
    hψ_diff.continuousAt.tendsto.eventually
      ((hφ.eventually (by norm_num)).mono fun z hz ↦ hz.differentiableAt (by norm_num))
  have hev : (fun z ↦ fderiv ℝ (φ ∘ ψ) z w) =ᶠ[𝓝 y]
      fun z ↦ fderiv ℝ φ (ψ z) (fderiv ℝ ψ z w) := by
    filter_upwards [hψ_cont, hφ_cont] with z hzψ hzφ
    rw [fderiv_comp z hzφ hzψ, ContinuousLinearMap.comp_apply]
  have hA : HasFDerivAt (fun z ↦ fderiv ℝ φ (ψ z))
      ((fderiv ℝ (fderiv ℝ φ) (ψ y)).comp (fderiv ℝ ψ y)) y :=
    (hdφ_diff.hasFDerivAt).comp y hψ_diff.hasFDerivAt
  have hB' : HasFDerivAt (fun z ↦ fderiv ℝ ψ z w)
      ((ContinuousLinearMap.apply ℝ F w).comp (fderiv ℝ (fderiv ℝ ψ) y)) y :=
    (ContinuousLinearMap.apply ℝ F w).hasFDerivAt.comp y hdψ_diff.hasFDerivAt
  have hclm := hA.clm_apply hB'
  rw [hev.fderiv_eq, hclm.fderiv]
  simp [hdφ]

private lemma leviCivitaConnection_const_ambient_aux (v : EllipsoidAmbient) (x : EllipsoidAmbient)
    (w : TangentSpace 𝓘(ℝ, EllipsoidAmbient) x) :
    leviCivitaConnection 𝓘(ℝ, EllipsoidAmbient) EllipsoidAmbient
      (fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) y).symm v) x w = 0 := by
  have h := TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space
    (F := EllipsoidAmbient)
    (V := fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) y).symm v) (x := x)
    (differentiableAt_const v) (tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) x w)
  have h' := congrArg (tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) x).symm h
  rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply] at h'
  change _ = (tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) x).symm
    ((fderiv ℝ (fun _ : EllipsoidAmbient ↦ v) x) _) at h'
  rw [(hasFDerivAt_const v x).fderiv] at h'
  simpa using h'

/-- Ambient Euclidean space `EllipsoidAmbient` has vanishing Riemannian curvature tensor. -/
theorem curvatureTensor_ellipsoidAmbient (x : EllipsoidAmbient) :
    (leviCivitaConnection 𝓘(ℝ, EllipsoidAmbient) EllipsoidAmbient).curvatureTensor x = 0 := by
  let cov := leviCivitaConnection 𝓘(ℝ, EllipsoidAmbient) EllipsoidAmbient
  let C (a : EllipsoidAmbient) :
      (y : EllipsoidAmbient) → TangentSpace 𝓘(ℝ, EllipsoidAmbient) y :=
    fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) y).symm a
  have hC_sm : ∀ a, ContMDiff 𝓘(ℝ, EllipsoidAmbient) 𝓘(ℝ, EllipsoidAmbient).tangent ∞
      (T% (C a)) := fun a ↦ contMDiff_of_contDiff_ambient contDiff_const
  ext u v w
  have ha : C (tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) x u) x = u :=
    (tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) x).symm_apply_apply u
  have hb : C (tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) x v) x = v :=
    (tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) x).symm_apply_apply v
  have hc : C (tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) x w) x = w :=
    (tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) x).symm_apply_apply w
  rw [← ha, ← hb, ← hc, cov.curvatureTensor_apply x (hC_sm _) (hC_sm _) (hC_sm _),
    curvatureOperator_apply]
  have hz1 : (fun y ↦ cov (C (tangentSpaceCastModel _ x w)) y
      (C (tangentSpaceCastModel _ x v) y)) = 0 :=
    funext fun y ↦ leviCivitaConnection_const_ambient_aux _ y _
  have hz2 : (fun y ↦ cov (C (tangentSpaceCastModel _ x w)) y
      (C (tangentSpaceCastModel _ x u) y)) = 0 :=
    funext fun y ↦ leviCivitaConnection_const_ambient_aux _ y _
  rw [hz1, hz2, cov.isCovariantDerivativeOnUniv.zero]
  simpa [C] using leviCivitaConnection_const_ambient_aux _ x _

/-- Every ambient curvature `2`-form of `ellipsoidAdaptedFrame ha` vanishes identically. -/
theorem ellipsoid_curvatureForm_zero {a : ℝ} (ha : 0 < a) (x : EllipsoidAmbient) (i j : Fin 3) :
    (ellipsoidAdaptedFrame ha).curvatureForm i j x = 0 :=
  (ellipsoidAdaptedFrame ha).curvatureForm_eq_zero_of_flat
    (curvatureTensor_ellipsoidAmbient x) i j

/-- `γ₂ = 0` on `ellipsoidOpenU₀` for `ellipsoidAdaptedFrame ha`. -/
theorem ellipsoid_gamma_one_eq_zero {a : ℝ} (ha : 0 < a) {x : EllipsoidAmbient}
    (hx : x ∈ ellipsoidOpenU₀) :
    (ellipsoidAdaptedFrame ha).gamma 1 x = 0 := by
  rw [AdaptedOrthonormalFrameOn.gamma_def, ellipsoid_omega_zero_one ha hx,
    ContinuousAlternatingMap.smul_apply, (ellipsoidAdaptedFrame ha).theta_apply_b hx 0 1]
  simp

/-- `γ₃ = 0` on `ellipsoidOpenU₀` for `ellipsoidAdaptedFrame ha`. -/
theorem ellipsoid_gamma_two_eq_zero {a : ℝ} (ha : 0 < a) {x : EllipsoidAmbient}
    (hx : x ∈ ellipsoidOpenU₀) :
    (ellipsoidAdaptedFrame ha).gamma 2 x = 0 := by
  rw [AdaptedOrthonormalFrameOn.gamma_def, ellipsoid_omega_zero_one ha hx,
    ContinuousAlternatingMap.smul_apply, (ellipsoidAdaptedFrame ha).theta_apply_b hx 0 2]
  simp

/-- `α₁ = 0` on `ellipsoidOpenU₀` for `ellipsoidAdaptedFrame ha`. -/
theorem ellipsoid_alpha_zero_eq_zero {a : ℝ} (ha : 0 < a) {x : EllipsoidAmbient}
    (hx : x ∈ ellipsoidOpenU₀) :
    (ellipsoidAdaptedFrame ha).alpha 0 x = 0 := by
  rw [AdaptedOrthonormalFrameOn.alpha_def, show (0 : Fin 2).castSucc = 0 from rfl,
    ellipsoid_omega_zero_two ha hx, ContinuousAlternatingMap.smul_apply,
    (ellipsoidAdaptedFrame ha).theta_apply_b hx 0 2]
  simp

/-- `t₁₂ = 0` on `ellipsoidOpenU₀` for `ellipsoidAdaptedFrame ha`. -/
theorem ellipsoid_t12_eq_zero {a : ℝ} (ha : 0 < a) {x : EllipsoidAmbient}
    (hx : x ∈ ellipsoidOpenU₀) :
    (ellipsoidAdaptedFrame ha).t₁₂ x = 0 := by
  rw [AdaptedOrthonormalFrameOn.t₁₂_def, ellipsoid_omega_zero_two ha hx,
    ContinuousAlternatingMap.smul_apply, (ellipsoidAdaptedFrame ha).theta_apply_b hx 0 1]
  simp

/-- Ambient model-space relation between `mvfderiv` and `fderiv`. -/
theorem mvfderiv_ambient_eq_fderiv {φ : EllipsoidAmbient → ℝ} {x : EllipsoidAmbient}
    (v : TangentSpace 𝓘(ℝ, EllipsoidAmbient) x) :
    mvfderiv 𝓘(ℝ, EllipsoidAmbient) φ x v =
      fderiv ℝ φ x (tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) x v) := by
  rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply]; rfl

/-- Linear isomorphism `(Fin 3 → ℝ) ≃L[ℝ] EllipsoidAmbient` realizing `dψ(y)` when `y₃ > 0` and
`sin y₂ > 0`. -/
def ellipsoidSphericalMapCLE {a : ℝ} (ha : 0 < a) {y : Fin 3 → ℝ}
    (hy₃ : 0 < y 2) (hy₂ : 0 < Real.sin (y 1)) :
    (Fin 3 → ℝ) ≃L[ℝ] EllipsoidAmbient :=
  let hx := ellipsoidSphericalMap_mem_openU₀ ha hy₃ hy₂
  let L := fderiv ℝ (ellipsoidSphericalMap a) y
  have hsurj : Function.Surjective L := fun x ↦ by
    let B₀ := basisOfOrthonormalOfCardEqFinrank (orthonormal_ellipsoidFrameB a hx) (by simp)
    have hB₀ : Orthonormal ℝ B₀ := by
      rw [coe_basisOfOrthonormalOfCardEqFinrank]
      exact orthonormal_ellipsoidFrameB a hx
    let B : OrthonormalBasis (Fin 3) ℝ EllipsoidAmbient := B₀.toOrthonormalBasis hB₀
    have hrepr : x = ∑ i : Fin 3, inner ℝ (ellipsoidFrameB a (ellipsoidSphericalMap a y) i) x •
        ellipsoidFrameB a (ellipsoidSphericalMap a y) i := by
      conv_lhs => rw [← B.sum_repr' x]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hBi : B i = ellipsoidFrameB a (ellipsoidSphericalMap a y) i := by simp [B, B₀]
      rw [hBi]
    refine ⟨∑ i : Fin 3, inner ℝ (ellipsoidFrameB a (ellipsoidSphericalMap a y) i) x •
      ellipsoidCoordFrameKehys a y i, ?_⟩
    dsimp only [L]
    simp only [map_sum, map_smul, fderiv_ellipsoidSphericalMap_kehys ha hy₃ hy₂]
    exact hrepr.symm
  have hbij : Function.Bijective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp : Module.finrank ℝ (Fin 3 → ℝ) = Module.finrank ℝ EllipsoidAmbient)).mpr hsurj
      |> fun hinj ↦ ⟨hinj, hsurj⟩
  (LinearEquiv.ofBijective L.toLinearMap hbij).toContinuousLinearEquiv

theorem ellipsoidSphericalMapCLE_coe {a : ℝ} (ha : 0 < a) {y : Fin 3 → ℝ}
    (hy₃ : 0 < y 2) (hy₂ : 0 < Real.sin (y 1)) :
    (ellipsoidSphericalMapCLE ha hy₃ hy₂ : (Fin 3 → ℝ) →L[ℝ] EllipsoidAmbient) =
      fderiv ℝ (ellipsoidSphericalMap a) y := by
  ext v; rfl

/-- Explicit Jacobian `fderiv ℝ (ellipsoidSphericalMap a) y v`. -/
theorem fderiv_ellipsoidSphericalMap_eq {a : ℝ} (ha : 0 < a) (y : Fin 3 → ℝ) (v : Fin 3 → ℝ) :
    fderiv ℝ (ellipsoidSphericalMap a) y v =
      !₂[(-a * y 2 * Real.sin (y 0) * Real.sin (y 1)) * v 0 +
          (a * y 2 * Real.cos (y 0) * Real.cos (y 1)) * v 1 +
          (a * Real.cos (y 0) * Real.sin (y 1)) * v 2,
        (a * y 2 * Real.cos (y 0) * Real.sin (y 1)) * v 0 +
          (a * y 2 * Real.sin (y 0) * Real.cos (y 1)) * v 1 +
          (a * Real.sin (y 0) * Real.sin (y 1)) * v 2,
        (-y 2 * Real.sin (y 1)) * v 1 + Real.cos (y 1) * v 2] := by
  let _ := ha
  let p0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0
  let p1 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1
  let p2 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2
  have hc0 := (Real.hasDerivAt_cos (y 0)).comp_hasFDerivAt y p0.hasFDerivAt
  have hs0 := (Real.hasDerivAt_sin (y 0)).comp_hasFDerivAt y p0.hasFDerivAt
  have hc1 := (Real.hasDerivAt_cos (y 1)).comp_hasFDerivAt y p1.hasFDerivAt
  have hs1 := (Real.hasDerivAt_sin (y 1)).comp_hasFDerivAt y p1.hasFDerivAt
  have h0 : HasFDerivAt (fun z : Fin 3 → ℝ ↦ a * z 2 * Real.cos (z 0) * Real.sin (z 1))
      ((-a * y 2 * Real.sin (y 0) * Real.sin (y 1)) • p0 +
        (a * y 2 * Real.cos (y 0) * Real.cos (y 1)) • p1 +
        (a * Real.cos (y 0) * Real.sin (y 1)) • p2) y :=
    (((p2.hasFDerivAt.const_mul a).mul hc0).mul hs1).congr_fderiv
      (by ext w; simp [p0, p1, p2]; ring)
  have h1 : HasFDerivAt (fun z : Fin 3 → ℝ ↦ a * z 2 * Real.sin (z 0) * Real.sin (z 1))
      ((a * y 2 * Real.cos (y 0) * Real.sin (y 1)) • p0 +
        (a * y 2 * Real.sin (y 0) * Real.cos (y 1)) • p1 +
        (a * Real.sin (y 0) * Real.sin (y 1)) • p2) y :=
    (((p2.hasFDerivAt.const_mul a).mul hs0).mul hs1).congr_fderiv
      (by ext w; simp [p0, p1, p2]; ring)
  have h2 : HasFDerivAt (fun z : Fin 3 → ℝ ↦ z 2 * Real.cos (z 1))
      ((-y 2 * Real.sin (y 1)) • p1 + Real.cos (y 1) • p2) y :=
    (p2.hasFDerivAt.mul hc1).congr_fderiv (by ext w; simp [p1, p2]; ring)
  let g : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun z ↦
    ![a * z 2 * Real.cos (z 0) * Real.sin (z 1),
      a * z 2 * Real.sin (z 0) * Real.sin (z 1), z 2 * Real.cos (z 1)]
  have hpi : HasFDerivAt g
      (ContinuousLinearMap.pi ![
        (-a * y 2 * Real.sin (y 0) * Real.sin (y 1)) • p0 +
          (a * y 2 * Real.cos (y 0) * Real.cos (y 1)) • p1 +
          (a * Real.cos (y 0) * Real.sin (y 1)) • p2,
        (a * y 2 * Real.cos (y 0) * Real.sin (y 1)) • p0 +
          (a * y 2 * Real.sin (y 0) * Real.cos (y 1)) • p1 +
          (a * Real.sin (y 0) * Real.sin (y 1)) • p2,
        (-y 2 * Real.sin (y 1)) • p1 + Real.cos (y 1) • p2]) y :=
    hasFDerivAt_pi.mpr fun k ↦ by fin_cases k; exacts [h0, h1, h2]
  let toE : (Fin 3 → ℝ) →L[ℝ] EllipsoidAmbient :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap
  have heq : ellipsoidSphericalMap a = ⇑toE ∘ g := by
    funext z; ext k; fin_cases k <;> simp [toE, g]
  have hall := toE.hasFDerivAt.comp y hpi
  rw [← heq] at hall
  rw [hall.fderiv]
  ext k; fin_cases k <;> simp [toE, p0, p1, p2]

/-- Coordinate-frame expansion of `ellipsoidCoordFrameKehys a y` (`\label{kehys}`). -/
theorem ellipsoidCoordFrameKehys_eq {a : ℝ} (ha : 0 < a) {y : Fin 3 → ℝ}
    (hy₃ : 0 < y 2) (hy₂ : 0 < Real.sin (y 1)) :
    ellipsoidCoordFrameKehys a y 0 =
        (1 / (a * y 2 * Real.sin (y 1))) • Pi.single 0 1 ∧
      ellipsoidCoordFrameKehys a y 1 =
        (1 / (y 2 * ellipsoidLambda a (y 1))) • Pi.single 1 1 ∧
      ellipsoidCoordFrameKehys a y 2 =
        ((1 - a ^ 2) * Real.sin (2 * y 1) / (2 * a * y 2 * ellipsoidLambda a (y 1))) •
          Pi.single 1 1 + (ellipsoidLambda a (y 1) / a) • Pi.single 2 1 := by
  have hinj : Function.Injective (fderiv ℝ (ellipsoidSphericalMap a) y) := by
    rw [← ellipsoidSphericalMapCLE_coe ha hy₃ hy₂]
    exact (ellipsoidSphericalMapCLE ha hy₃ hy₂).injective
  obtain ⟨hb0, hb1, hb2⟩ := ellipsoidFrameB_sphericalMap ha hy₃ hy₂
  have htrig : Real.cos (y 1) ^ 2 + Real.sin (y 1) ^ 2 = 1 := Real.cos_sq_add_sin_sq (y 1)
  have ha_ne : a ≠ 0 := ha.ne'
  have hy₃_ne : y 2 ≠ 0 := hy₃.ne'
  have hy₂_ne : Real.sin (y 1) ≠ 0 := hy₂.ne'
  have hlam_ne : ellipsoidLambda a (y 1) ≠ 0 := (ellipsoidLambda_pos ha (y 1)).ne'
  refine ⟨hinj ?_, hinj ?_, hinj ?_⟩
  · rw [fderiv_ellipsoidSphericalMap_kehys ha hy₃ hy₂ 0, hb0, fderiv_ellipsoidSphericalMap_eq ha]
    ext k; fin_cases k <;> simp <;> field_simp [ha_ne, hy₃_ne, hy₂_ne]
  · rw [fderiv_ellipsoidSphericalMap_kehys ha hy₃ hy₂ 1, hb1, fderiv_ellipsoidSphericalMap_eq ha]
    ext k; fin_cases k <;> simp <;> field_simp [hy₃_ne, hlam_ne]
  · rw [fderiv_ellipsoidSphericalMap_kehys ha hy₃ hy₂ 2, hb2, fderiv_ellipsoidSphericalMap_eq ha]
    ext k; fin_cases k <;>
      simp [Real.sin_two_mul] <;>
      field_simp [ha_ne, hy₃_ne, hlam_ne] <;>
      rw [ellipsoidLambda_sq]
    · linear_combination -Real.cos (y 0) * htrig
    · linear_combination -Real.sin (y 0) * htrig
    · linear_combination -a ^ 2 * Real.cos (y 1) * htrig

/-- Adapted-frame coefficients `t₁₁, t₂₂, t₁₂, t₂₁, γ₁, γ₂, γ₃, α₁, α₂` at a general ambient
point `ψ(y)` (`y₃ > 0`, `sin y₂ > 0`). -/
theorem ellipsoid_frameCoeffs_sphericalMap {a : ℝ} (ha : 0 < a) {y : Fin 3 → ℝ}
    (hy₃ : 0 < y 2) (hy₂ : 0 < Real.sin (y 1)) :
    let F := ellipsoidAdaptedFrame ha
    let x := ellipsoidSphericalMap a y
    let lam := ellipsoidLambda a (y 1)
    F.t₁₁ x = -1 / (a * y 2 * lam) ∧
      F.t₂₂ x = -a / (y 2 * lam ^ 3) ∧
      F.t₁₂ x = 0 ∧
      F.t₂₁ x = 0 ∧
      F.gamma 0 x = Real.cos (y 1) / (y 2 * lam * Real.sin (y 1)) ∧
      F.gamma 1 x = 0 ∧
      F.gamma 2 x = 0 ∧
      F.alpha 0 x = 0 ∧
      F.alpha 1 x = (1 - a ^ 2) * Real.sin (2 * y 1) / (2 * y 2 * lam ^ 3) := by
  intro F x lam
  have hx : x ∈ ellipsoidOpenU₀ := ellipsoidSphericalMap_mem_openU₀ ha hy₃ hy₂
  obtain ⟨hω01, hω02, hω12⟩ := ellipsoid_connectionForms_spherical ha hy₃ hy₂
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [AdaptedOrthonormalFrameOn.t₁₁_def, hω02, ContinuousAlternatingMap.smul_apply,
      F.theta_apply_b hx 0 0]; simp [lam, neg_div]
  · rw [AdaptedOrthonormalFrameOn.t₂₂_def, hω12, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
      F.theta_apply_b hx 1 1, F.theta_apply_b hx 2 1]; simp [lam, neg_div]
  · exact ellipsoid_t12_eq_zero ha hx
  · rw [AdaptedOrthonormalFrameOn.t₂₁_def, hω12, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
      F.theta_apply_b hx 1 0, F.theta_apply_b hx 2 0]; simp
  · rw [AdaptedOrthonormalFrameOn.gamma_def, hω01, ContinuousAlternatingMap.smul_apply,
      F.theta_apply_b hx 0 0]; simp [lam]
  · exact ellipsoid_gamma_one_eq_zero ha hx
  · exact ellipsoid_gamma_two_eq_zero ha hx
  · exact ellipsoid_alpha_zero_eq_zero ha hx
  · rw [AdaptedOrthonormalFrameOn.alpha_def, show (1 : Fin 2).castSucc = 1 from rfl, hω12,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.smul_apply, F.theta_apply_b hx 1 2, F.theta_apply_b hx 2 2]
    simp [lam]

/-- Directional derivatives of a smooth ambient scalar function `φ` along the adapted frame
`b^1, b^2, b^3` at `ψ(y)` in spherical coordinates. -/
theorem mvfderiv_sphericalMap_b {a : ℝ} (ha : 0 < a) {y : Fin 3 → ℝ}
    (hy₃ : 0 < y 2) (hy₂ : 0 < Real.sin (y 1)) {φ : EllipsoidAmbient → ℝ}
    (hφ : DifferentiableAt ℝ φ (ellipsoidSphericalMap a y)) :
    let F := ellipsoidAdaptedFrame ha
    let ψ := ellipsoidSphericalMap a
    let lam := ellipsoidLambda a (y 1)
    mvfderiv 𝓘(ℝ, EllipsoidAmbient) φ (ψ y) (F.b 0 (ψ y)) =
        (1 / (a * y 2 * Real.sin (y 1))) * fderiv ℝ (φ ∘ ψ) y (Pi.single 0 1) ∧
      mvfderiv 𝓘(ℝ, EllipsoidAmbient) φ (ψ y) (F.b 1 (ψ y)) =
        (1 / (y 2 * lam)) * fderiv ℝ (φ ∘ ψ) y (Pi.single 1 1) ∧
      mvfderiv 𝓘(ℝ, EllipsoidAmbient) φ (ψ y) (F.b 2 (ψ y)) =
        ((1 - a ^ 2) * Real.sin (2 * y 1) / (2 * a * y 2 * lam)) *
            fderiv ℝ (φ ∘ ψ) y (Pi.single 1 1) +
          (lam / a) * fderiv ℝ (φ ∘ ψ) y (Pi.single 2 1) := by
  intro F ψ lam
  have hψ_md : DifferentiableAt ℝ ψ y :=
    (contDiff_ellipsoidSphericalMap a).differentiable (by simp) y
  obtain ⟨hV0, hV1, hV2⟩ := ellipsoidCoordFrameKehys_eq ha hy₃ hy₂
  have hcomp (k : Fin 3) : mvfderiv 𝓘(ℝ, EllipsoidAmbient) φ (ψ y) (F.b k (ψ y)) =
      fderiv ℝ (φ ∘ ψ) y (ellipsoidCoordFrameKehys a y k) := by
    have hbk : tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) (ψ y) (F.b k (ψ y)) =
        fderiv ℝ ψ y (ellipsoidCoordFrameKehys a y k) := by
      rw [ellipsoidAdaptedFrame_b_apply, fderiv_ellipsoidSphericalMap_kehys ha hy₃ hy₂ k]
    rw [mvfderiv_ambient_eq_fderiv, hbk, ← ContinuousLinearMap.comp_apply,
      ← fderiv_comp y hφ hψ_md]
  refine ⟨?_, ?_, ?_⟩
  · rw [hcomp 0, hV0, map_smul, smul_eq_mul]
  · rw [hcomp 1, hV1, map_smul, smul_eq_mul]
  · rw [hcomp 2, hV2, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

end FrameAndSphericalHelpers

/-! ### 2. Section 4 Divergence-Free Examples (`laplace.tex`, lines 425–431) -/

section DivFreeExamples

/-- **Surface divergence-free example on the biaxial ellipsoid (`laplace.tex`, lines 425–426)**:
for `v = (a z₁ / λ) b_z¹ - (z₂ / sin z₂) b_z²`, `div(v) = 0` at `p = ellipsoidSphericalChart ha z`.
-/
theorem ellipsoid_divFree_surface_example {a : ℝ} (ha : 0 < a)
    (z : EuclideanSpace ℝ (Fin 2)) (hz : 0 < Real.sin (z 1))
    {v : Π q : Ellipsoid ha ha one_pos, TangentSpace (𝓡 2) q}
    (hv : ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (T% v))
    (hv0 : ∀ᶠ w in 𝓝 z, inner ℝ ((ellipsoidAdaptedFrame ha).bz 0
        (ellipsoidSphericalChart ha w)) (v (ellipsoidSphericalChart ha w)) =
      a * w 0 / ellipsoidLambda a (w 1))
    (hv1 : ∀ᶠ w in 𝓝 z, inner ℝ ((ellipsoidAdaptedFrame ha).bz 1
        (ellipsoidSphericalChart ha w)) (v (ellipsoidSphericalChart ha w)) =
      -w 1 / Real.sin (w 1)) :
    divergence (𝓡 2) v (ellipsoidSphericalChart ha z) = 0 := by
  let F := ellipsoidAdaptedFrame ha
  let p := ellipsoidSphericalChart ha z
  let ch := ellipsoidSphericalChart ha
  let lam := ellipsoidLambda a (z 1)
  have hp : p ∈ ellipsoidOpenU ha := ellipsoidSphericalChart_mem_openU ha hz
  have hf : IsIsometricImmersion (𝓡 2) 𝓘(ℝ, EllipsoidAmbient) ∞
      (ellipsoidCoe (hA := ha) (hB := ha) (hC := one_pos)) :=
    isIsometricImmersion_ellipsoidCoe ha ha one_pos
  have hdiv := F.divergence_intrinsic_frame_expansion hp hf (hv.mdifferentiable (by simp) p)
  have hcoeffs := ellipsoid_frameCoeffs_sphericalChart ha hz
  have hγ0 : F.gamma 0 (ellipsoidCoe p) = Real.cos (z 1) / (lam * Real.sin (z 1)) :=
    hcoeffs.2.2.2.2.2.2.1
  have hγ1 : F.gamma 1 (ellipsoidCoe p) = 0 := hcoeffs.2.2.2.2.2.2.2.1
  have hv0z : inner ℝ (F.bz 0 p) (v p) = a * z 0 / lam := hv0.self_of_nhds
  have hv1z : inner ℝ (F.bz 1 p) (v p) = -z 1 / Real.sin (z 1) := hv1.self_of_nhds
  have hch_md : MDifferentiableAt (𝓡 2) (𝓡 2) ch z :=
    (contMDiff_ellipsoidSphericalChart ha).mdifferentiable (by simp) z
  have hφ_md (j : Fin 2) :
      MDifferentiableAt (𝓡 2) 𝓘(ℝ)
        (fun q : Ellipsoid ha ha one_pos ↦ inner ℝ (F.bz j q) (v q)) p :=
    MDifferentiableAt.inner_bundle (IB := 𝓡 2) (F := EuclideanSpace ℝ (Fin 2))
      (E := fun q ↦ TangentSpace (𝓡 2) q) (b := id) (F.bz_mdifferentiableAt hp j)
      (hv.mdifferentiable (by simp) p)
  obtain ⟨hk0, hk1⟩ := mfderiv_ellipsoidSphericalChart_kehys ha hz
  have hdiff0 : DifferentiableAt ℝ
      (fun w ↦ inner ℝ (F.bz 0 (ch w)) (v (ch w))) z :=
    mdifferentiableAt_iff_differentiableAt.mp ((hφ_md 0).comp z hch_md)
  have hdiff1 : DifferentiableAt ℝ
      (fun w ↦ inner ℝ (F.bz 1 (ch w)) (v (ch w))) z :=
    mdifferentiableAt_iff_differentiableAt.mp ((hφ_md 1).comp z hch_md)
  have hd_bz0 : mvfderiv (𝓡 2) (fun q ↦ inner ℝ (F.bz 0 q) (v q)) p (F.bz 0 p) =
      1 / (lam * Real.sin (z 1)) := by
    rw [← hk0, ← mvfderiv_comp_apply z (hφ_md 0) hch_md, map_smul, smul_eq_mul, mvfderiv_eq_fderiv,
      ContinuousLinearMap.comp_apply, show (tangentSpaceCastModel (𝓡 2) z).symm =
        (NormedSpace.fromTangentSpace z).symm from rfl, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ z + t • EuclideanSpace.single 0 1
    have hγ : HasDerivAt γ (EuclideanSpace.single 0 1) 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (𝕜 := ℝ) 0 (1 : ℝ))).const_add
        z).congr_deriv (one_smul _ _)
    have hγ0 : γ 0 = z := by simp [γ]
    have hcomp_ev : ((fun w ↦ inner ℝ (F.bz 0 (ch w)) (v (ch w))) ∘ γ) =ᶠ[𝓝 0]
        fun t ↦ a * (z 0 + t) / lam := by
      filter_upwards [(hγ0 ▸ hγ.continuousAt.tendsto).eventually hv0] with t ht
      change inner ℝ (F.bz 0 (ch (γ t))) (v (ch (γ t))) = _
      rw [ht]
      simp [γ, lam]
    have hline : HasDerivAt (fun t : ℝ ↦ a * (z 0 + t) / lam) (a / lam) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ z 0 + t) 1 0 :=
        (hasDerivAt_id (0 : ℝ)).const_add (z 0)
      exact ((h1.const_mul a).div_const lam).congr_deriv (by ring)
    have hcomp_der : HasDerivAt ((fun w ↦ inner ℝ (F.bz 0 (ch w)) (v (ch w))) ∘ γ)
        (fderiv ℝ (fun w ↦ inner ℝ (F.bz 0 (ch w)) (v (ch w))) z (EuclideanSpace.single 0 1))
        0 := by
      have hfd : HasFDerivAt (fun w ↦ inner ℝ (F.bz 0 (ch w)) (v (ch w)))
          (fderiv ℝ (fun w ↦ inner ℝ (F.bz 0 (ch w)) (v (ch w))) z) (γ 0) := by
        rw [hγ0]; exact hdiff0.hasFDerivAt
      exact hfd.comp_hasDerivAt 0 hγ
    have hder := hcomp_der.unique (hline.congr_of_eventuallyEq hcomp_ev)
    dsimp only [ch, Function.comp_def]
    rw [hder]
    have ha_ne : a ≠ 0 := ha.ne'
    have hs_ne : Real.sin (z 1) ≠ 0 := hz.ne'
    have hlam_ne : lam ≠ 0 := (ellipsoidLambda_pos ha (z 1)).ne'
    field_simp [ha_ne, hs_ne, hlam_ne]
  have hd_bz1 : mvfderiv (𝓡 2) (fun q ↦ inner ℝ (F.bz 1 q) (v q)) p (F.bz 1 p) =
      (z 1 * Real.cos (z 1) - Real.sin (z 1)) / (lam * Real.sin (z 1) ^ 2) := by
    rw [← hk1, ← mvfderiv_comp_apply z (hφ_md 1) hch_md, map_smul, smul_eq_mul, mvfderiv_eq_fderiv,
      ContinuousLinearMap.comp_apply, show (tangentSpaceCastModel (𝓡 2) z).symm =
        (NormedSpace.fromTangentSpace z).symm from rfl, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ z + t • EuclideanSpace.single 1 1
    have hγ : HasDerivAt γ (EuclideanSpace.single 1 1) 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (𝕜 := ℝ) 1 (1 : ℝ))).const_add
        z).congr_deriv (one_smul _ _)
    have hγ0 : γ 0 = z := by simp [γ]
    have hcomp_ev : ((fun w ↦ inner ℝ (F.bz 1 (ch w)) (v (ch w))) ∘ γ) =ᶠ[𝓝 0]
        fun t ↦ -(z 1 + t) / Real.sin (z 1 + t) := by
      filter_upwards [(hγ0 ▸ hγ.continuousAt.tendsto).eventually hv1] with t ht
      change inner ℝ (F.bz 1 (ch (γ t))) (v (ch (γ t))) = _
      rw [ht]
      simp [γ]
    have hline : HasDerivAt (fun t : ℝ ↦ -(z 1 + t) / Real.sin (z 1 + t))
        ((z 1 * Real.cos (z 1) - Real.sin (z 1)) / Real.sin (z 1) ^ 2) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ z 1 + t) 1 0 :=
        (hasDerivAt_id (0 : ℝ)).const_add (z 1)
      have hn : HasDerivAt (fun t : ℝ ↦ -(z 1 + t)) (-1) 0 := h1.neg
      have hd : HasDerivAt (fun t : ℝ ↦ Real.sin (z 1 + t)) (Real.cos (z 1)) 0 :=
        ((Real.hasDerivAt_sin (z 1 + 0)).comp 0 h1).congr_deriv (by rw [add_zero, mul_one])
      refine (hn.div hd (by simpa using hz.ne')).congr_deriv ?_
      simp; ring
    have hcomp_der : HasDerivAt ((fun w ↦ inner ℝ (F.bz 1 (ch w)) (v (ch w))) ∘ γ)
        (fderiv ℝ (fun w ↦ inner ℝ (F.bz 1 (ch w)) (v (ch w))) z (EuclideanSpace.single 1 1))
        0 := by
      have hfd : HasFDerivAt (fun w ↦ inner ℝ (F.bz 1 (ch w)) (v (ch w)))
          (fderiv ℝ (fun w ↦ inner ℝ (F.bz 1 (ch w)) (v (ch w))) z) (γ 0) := by
        rw [hγ0]; exact hdiff1.hasFDerivAt
      exact hfd.comp_hasDerivAt 0 hγ
    have hder := hcomp_der.unique (hline.congr_of_eventuallyEq hcomp_ev)
    dsimp only [ch, Function.comp_def]
    rw [hder]
    dsimp only [lam]
    have hs_ne : Real.sin (z 1) ≠ 0 := hz.ne'
    have hlam_ne : ellipsoidLambda a (z 1) ≠ 0 := (ellipsoidLambda_pos ha (z 1)).ne'
    field_simp [hs_ne, hlam_ne]
  rw [hdiv, Fin.sum_univ_two, hγ0, hγ1, hv0z, hv1z, hd_bz0, hd_bz1]
  have hs_ne : Real.sin (z 1) ≠ 0 := hz.ne'
  have hlam_ne : lam ≠ 0 := (ellipsoidLambda_pos ha (z 1)).ne'
  field_simp [hs_ne, hlam_ne]; ring

/-- **Ambient divergence-free PDE on the biaxial ellipsoid (`laplace.tex`, lines 427–430)**:
extending `u¹(ψ y) = a y₁ / λ(y₂)` and `u²(ψ y) = -y₂ / sin y₂` near `ψ(y)` (`y₃ > 0, sin y₂ > 0`),
`div(u)(ψ y) = 0` holds iff `u³(ψ y) = U₃(y)` solves the first-order PDE
`((1 - a²) sin(2 y₂) / (2 a y₃ λ)) ∂₂ U₃ + (λ / a) ∂₃ U₃ + ((a² + λ²) / (a λ³ y₃)) U₃ =
((a² - 1) cos(y₂) y₂) / (y₃ λ³)` (with `y₃` restored in the RHS denominator). -/
theorem ellipsoid_divFree_ambient_pde {a : ℝ} (ha : 0 < a) (y : Fin 3 → ℝ)
    (hy₃ : 0 < y 2) (hy₂ : 0 < Real.sin (y 1))
    {u : Π x : EllipsoidAmbient, TangentSpace 𝓘(ℝ, EllipsoidAmbient) x}
    (hu : ContMDiff 𝓘(ℝ, EllipsoidAmbient) 𝓘(ℝ, EllipsoidAmbient).tangent ∞ (T% u))
    (hu0 : ∀ᶠ w in 𝓝 y, inner ℝ ((ellipsoidAdaptedFrame ha).b 0
        (ellipsoidSphericalMap a w)) (u (ellipsoidSphericalMap a w)) =
      a * w 0 / ellipsoidLambda a (w 1))
    (hu1 : ∀ᶠ w in 𝓝 y, inner ℝ ((ellipsoidAdaptedFrame ha).b 1
        (ellipsoidSphericalMap a w)) (u (ellipsoidSphericalMap a w)) =
      -w 1 / Real.sin (w 1)) :
    let F := ellipsoidAdaptedFrame ha
    let lam := ellipsoidLambda a (y 1)
    let U₃ : (Fin 3 → ℝ) → ℝ := fun w ↦
      inner ℝ (F.b 2 (ellipsoidSphericalMap a w)) (u (ellipsoidSphericalMap a w))
    divergence 𝓘(ℝ, EllipsoidAmbient) u (ellipsoidSphericalMap a y) = 0 ↔
      ((1 - a ^ 2) * Real.sin (2 * y 1) / (2 * a * y 2 * lam)) *
          fderiv ℝ U₃ y (Pi.single 1 1) +
        (lam / a) * fderiv ℝ U₃ y (Pi.single 2 1) +
        ((a ^ 2 + lam ^ 2) / (a * lam ^ 3 * y 2)) * U₃ y =
        ((a ^ 2 - 1) * Real.cos (y 1) * y 1) / (y 2 * lam ^ 3) := by
  intro F lam U₃
  let ψ := ellipsoidSphericalMap a
  have hyU : ψ y ∈ ellipsoidOpenU₀ := ellipsoidSphericalMap_mem_openU₀ ha hy₃ hy₂
  have hdiv := F.divergence_frame_expansion hyU (hu.mdifferentiable (by simp) (ψ y))
  obtain ⟨ht11, ht22, _, _, hγ0, hγ1, _, hα0, hα1⟩ :=
    ellipsoid_frameCoeffs_sphericalMap ha hy₃ hy₂
  have hu0y : inner ℝ (F.b 0 (ψ y)) (u (ψ y)) = a * y 0 / lam := hu0.self_of_nhds
  have hu1y : inner ℝ (F.b 1 (ψ y)) (u (ψ y)) = -y 1 / Real.sin (y 1) := hu1.self_of_nhds
  have hφ_md (k : Fin 3) :
      DifferentiableAt ℝ (fun q ↦ inner ℝ (F.b k q) (u q)) (ψ y) := by
    have hcmd : ContMDiffWithinAt 𝓘(ℝ, EllipsoidAmbient) 𝓘(ℝ) ∞
        (fun q ↦ inner ℝ (F.b k q) (u q)) ellipsoidOpenU₀ (ψ y) :=
      ContMDiffWithinAt.inner_bundle (IB := 𝓘(ℝ, EllipsoidAmbient))
        (F.isLocalFrameOn_b.contMDiffOn k (ψ y) hyU)
        (hu.contMDiffOn (ψ y) hyU)
    exact (contMDiffAt_iff_contDiffAt.mp
      (hcmd.contMDiffAt (isOpen_ellipsoidOpenU₀.mem_nhds hyU))).differentiableAt (by simp)
  have hψ_md : DifferentiableAt ℝ ψ y :=
    (contDiff_ellipsoidSphericalMap a).differentiable (by simp) y
  have hd_b0 : mvfderiv 𝓘(ℝ, EllipsoidAmbient) (fun q ↦ inner ℝ (F.b 0 q) (u q))
      (ψ y) (F.b 0 (ψ y)) = 1 / (y 2 * lam * Real.sin (y 1)) := by
    rw [(mvfderiv_sphericalMap_b ha hy₃ hy₂ (hφ_md 0)).1]
    let γ : ℝ → Fin 3 → ℝ := fun t ↦ y + t • Pi.single 0 1
    have hγ : HasDerivAt γ (Pi.single 0 1) 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single (M := fun _ ↦ ℝ) 0 (1 : ℝ))).const_add
        y).congr_deriv (one_smul _ _)
    have hγ0 : γ 0 = y := by simp [γ]
    have hcomp_ev : ((fun q ↦ inner ℝ (F.b 0 q) (u q)) ∘ ψ ∘ γ) =ᶠ[𝓝 0]
        fun t ↦ a * (y 0 + t) / lam := by
      filter_upwards [(hγ0 ▸ hγ.continuousAt.tendsto).eventually hu0] with t ht
      change inner ℝ (F.b 0 (ψ (γ t))) (u (ψ (γ t))) = _
      rw [ht]
      simp [γ, lam]
    have hline : HasDerivAt (fun t : ℝ ↦ a * (y 0 + t) / lam) (a / lam) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ y 0 + t) 1 0 :=
        (hasDerivAt_id (0 : ℝ)).const_add (y 0)
      exact ((h1.const_mul a).div_const lam).congr_deriv (by ring)
    have hcomp_der : HasDerivAt (((fun q ↦ inner ℝ (F.b 0 q) (u q)) ∘ ψ) ∘ γ)
        (fderiv ℝ ((fun q ↦ inner ℝ (F.b 0 q) (u q)) ∘ ψ) y (Pi.single 0 1)) 0 := by
      have hfd : HasFDerivAt ((fun q ↦ inner ℝ (F.b 0 q) (u q)) ∘ ψ)
          (fderiv ℝ ((fun q ↦ inner ℝ (F.b 0 q) (u q)) ∘ ψ) y) (γ 0) := by
        rw [hγ0]; exact ((hφ_md 0).comp y hψ_md).hasFDerivAt
      exact hfd.comp_hasDerivAt 0 hγ
    have hder := hcomp_der.unique (hline.congr_of_eventuallyEq hcomp_ev)
    rw [hder]
    have ha_ne : a ≠ 0 := ha.ne'
    have hy₃_ne : y 2 ≠ 0 := hy₃.ne'
    have hy₂_ne : Real.sin (y 1) ≠ 0 := hy₂.ne'
    have hlam_ne : lam ≠ 0 := (ellipsoidLambda_pos ha (y 1)).ne'
    field_simp [ha_ne, hy₃_ne, hy₂_ne, hlam_ne]
  have hd_b1 : mvfderiv 𝓘(ℝ, EllipsoidAmbient) (fun q ↦ inner ℝ (F.b 1 q) (u q))
      (ψ y) (F.b 1 (ψ y)) =
      (y 1 * Real.cos (y 1) - Real.sin (y 1)) / (y 2 * lam * Real.sin (y 1) ^ 2) := by
    rw [(mvfderiv_sphericalMap_b ha hy₃ hy₂ (hφ_md 1)).2.1]
    let γ : ℝ → Fin 3 → ℝ := fun t ↦ y + t • Pi.single 1 1
    have hγ : HasDerivAt γ (Pi.single 1 1) 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single (M := fun _ ↦ ℝ) 1 (1 : ℝ))).const_add
        y).congr_deriv (one_smul _ _)
    have hγ0 : γ 0 = y := by simp [γ]
    have hcomp_ev : ((fun q ↦ inner ℝ (F.b 1 q) (u q)) ∘ ψ ∘ γ) =ᶠ[𝓝 0]
        fun t ↦ -(y 1 + t) / Real.sin (y 1 + t) := by
      filter_upwards [(hγ0 ▸ hγ.continuousAt.tendsto).eventually hu1] with t ht
      change inner ℝ (F.b 1 (ψ (γ t))) (u (ψ (γ t))) = _
      rw [ht]
      simp [γ]
    have hline : HasDerivAt (fun t : ℝ ↦ -(y 1 + t) / Real.sin (y 1 + t))
        ((y 1 * Real.cos (y 1) - Real.sin (y 1)) / Real.sin (y 1) ^ 2) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ y 1 + t) 1 0 :=
        (hasDerivAt_id (0 : ℝ)).const_add (y 1)
      have hn : HasDerivAt (fun t : ℝ ↦ -(y 1 + t)) (-1) 0 := h1.neg
      have hd : HasDerivAt (fun t : ℝ ↦ Real.sin (y 1 + t)) (Real.cos (y 1)) 0 :=
        ((Real.hasDerivAt_sin (y 1 + 0)).comp 0 h1).congr_deriv (by rw [add_zero, mul_one])
      refine (hn.div hd (by simpa using hy₂.ne')).congr_deriv ?_
      simp; ring
    have hcomp_der : HasDerivAt (((fun q ↦ inner ℝ (F.b 1 q) (u q)) ∘ ψ) ∘ γ)
        (fderiv ℝ ((fun q ↦ inner ℝ (F.b 1 q) (u q)) ∘ ψ) y (Pi.single 1 1)) 0 := by
      have hfd : HasFDerivAt ((fun q ↦ inner ℝ (F.b 1 q) (u q)) ∘ ψ)
          (fderiv ℝ ((fun q ↦ inner ℝ (F.b 1 q) (u q)) ∘ ψ) y) (γ 0) := by
        rw [hγ0]; exact ((hφ_md 1).comp y hψ_md).hasFDerivAt
      exact hfd.comp_hasDerivAt 0 hγ
    have hder := hcomp_der.unique (hline.congr_of_eventuallyEq hcomp_ev)
    rw [hder]
    dsimp only [lam]
    have hy₃_ne : y 2 ≠ 0 := hy₃.ne'
    have hy₂_ne : Real.sin (y 1) ≠ 0 := hy₂.ne'
    have hlam_ne : ellipsoidLambda a (y 1) ≠ 0 := (ellipsoidLambda_pos ha (y 1)).ne'
    field_simp [hy₃_ne, hy₂_ne, hlam_ne]
  have hd_b2 := (mvfderiv_sphericalMap_b ha hy₃ hy₂ (hφ_md 2)).2.2
  rw [Fin.sum_univ_three, hγ0, hγ1, hα0, hα1, ht11, ht22, hu0y, hu1y, hd_b0, hd_b1, hd_b2] at hdiv
  have ha_ne : a ≠ 0 := ha.ne'
  have hy₃_ne : y 2 ≠ 0 := hy₃.ne'
  have hy₂_ne : Real.sin (y 1) ≠ 0 := hy₂.ne'
  have hlam_ne : ellipsoidLambda a (y 1) ≠ 0 := (ellipsoidLambda_pos ha (y 1)).ne'
  have hclean : divergence 𝓘(ℝ, EllipsoidAmbient) u (ψ y) =
      ((1 - a ^ 2) * Real.sin (2 * y 1) / (2 * a * y 2 * lam)) *
          fderiv ℝ U₃ y (Pi.single 1 1) +
        (lam / a) * fderiv ℝ U₃ y (Pi.single 2 1) +
        ((a ^ 2 + lam ^ 2) / (a * lam ^ 3 * y 2)) * U₃ y -
        ((a ^ 2 - 1) * Real.cos (y 1) * y 1) / (y 2 * lam ^ 3) := by
    rw [hdiv]
    dsimp only [U₃, ψ, lam, Function.comp_def]
    rw [Real.sin_two_mul]
    field_simp [ha_ne, hy₃_ne, hy₂_ne, hlam_ne]
    ring
  rw [hclean, sub_eq_zero]

/-- Specialization of `ellipsoid_divFree_ambient_pde` along `M` (`y₃ = 1`, `laplace.tex` line 430).
-/
theorem ellipsoid_divFree_ambient_pde_on_surface {a : ℝ} (ha : 0 < a)
    (z : EuclideanSpace ℝ (Fin 2)) (hz : 0 < Real.sin (z 1))
    {u : Π x : EllipsoidAmbient, TangentSpace 𝓘(ℝ, EllipsoidAmbient) x}
    (hu : ContMDiff 𝓘(ℝ, EllipsoidAmbient) 𝓘(ℝ, EllipsoidAmbient).tangent ∞ (T% u))
    (hu0 : ∀ᶠ w in 𝓝 (![z 0, z 1, 1] : Fin 3 → ℝ),
      inner ℝ ((ellipsoidAdaptedFrame ha).b 0 (ellipsoidSphericalMap a w))
        (u (ellipsoidSphericalMap a w)) = a * w 0 / ellipsoidLambda a (w 1))
    (hu1 : ∀ᶠ w in 𝓝 (![z 0, z 1, 1] : Fin 3 → ℝ),
      inner ℝ ((ellipsoidAdaptedFrame ha).b 1 (ellipsoidSphericalMap a w))
        (u (ellipsoidSphericalMap a w)) = -w 1 / Real.sin (w 1)) :
    let F := ellipsoidAdaptedFrame ha
    let p := ellipsoidSphericalChart ha z
    let y : Fin 3 → ℝ := ![z 0, z 1, 1]
    let lam := ellipsoidLambda a (z 1)
    let U₃ : (Fin 3 → ℝ) → ℝ := fun w ↦
      inner ℝ (F.b 2 (ellipsoidSphericalMap a w)) (u (ellipsoidSphericalMap a w))
    divergence 𝓘(ℝ, EllipsoidAmbient) u (ellipsoidCoe p) = 0 ↔
      ((1 - a ^ 2) * Real.sin (2 * z 1) / (2 * a * lam)) * fderiv ℝ U₃ y (Pi.single 1 1) +
        (lam / a) * fderiv ℝ U₃ y (Pi.single 2 1) +
        ((a ^ 2 + lam ^ 2) / (a * lam ^ 3)) * U₃ y =
        ((a ^ 2 - 1) * Real.cos (z 1) * z 1) / lam ^ 3 := by
  have hpde := ellipsoid_divFree_ambient_pde ha ![z 0, z 1, 1] one_pos hz hu hu0 hu1
  have hy1 : (![z 0, z 1, 1] : Fin 3 → ℝ) 1 = z 1 := rfl
  have hy2 : (![z 0, z 1, 1] : Fin 3 → ℝ) 2 = 1 := rfl
  rw [← ellipsoidCoe_sphericalChart ha z] at hpde
  simpa [hy1, hy2, mul_one, one_mul] using hpde

/-- **Erratum #4 counterexample (`laplace.tex`, line 430, `arXiv:2405.11562v1`)**:
for `a = 2` and `y = ![0, π / 4, 2]` (away from `M` where `y₃ = 2 ≠ 1`), there exists a smooth
ambient vector field `u` satisfying `u¹(ψ w) = a w₀ / λ(w₁)` and `u²(ψ w) = -w₁ / sin(w₁)` near
`y` with `div(u)(ψ y) = 0`, yet the ambient divergence-free PDE evaluates to
`((a² - 1) cos(y₂) y₂) / (2 λ³) ≠ ((a² - 1) cos(y₂) y₂) / λ³`, refuting the printed right-hand
side without `y₃` in the denominator. -/
theorem ellipsoid_divFree_ambient_pde_counterexample :
    let a : ℝ := 2
    let ha : 0 < a := by norm_num
    let y : Fin 3 → ℝ := ![0, Real.pi / 4, 2]
    let F := ellipsoidAdaptedFrame ha
    let lam := ellipsoidLambda a (y 1)
    ∃ u : Π x : EllipsoidAmbient, TangentSpace 𝓘(ℝ, EllipsoidAmbient) x,
      let U₃ : (Fin 3 → ℝ) → ℝ := fun w ↦
        inner ℝ (F.b 2 (ellipsoidSphericalMap a w)) (u (ellipsoidSphericalMap a w))
      ContMDiff 𝓘(ℝ, EllipsoidAmbient) 𝓘(ℝ, EllipsoidAmbient).tangent ∞ (T% u) ∧
        (∀ᶠ w in 𝓝 y, inner ℝ (F.b 0 (ellipsoidSphericalMap a w))
          (u (ellipsoidSphericalMap a w)) = a * w 0 / ellipsoidLambda a (w 1)) ∧
        (∀ᶠ w in 𝓝 y, inner ℝ (F.b 1 (ellipsoidSphericalMap a w))
          (u (ellipsoidSphericalMap a w)) = -w 1 / Real.sin (w 1)) ∧
        divergence 𝓘(ℝ, EllipsoidAmbient) u (ellipsoidSphericalMap a y) = 0 ∧
        ((1 - a ^ 2) * Real.sin (2 * y 1) / (2 * a * y 2 * lam)) *
            fderiv ℝ U₃ y (Pi.single 1 1) +
          (lam / a) * fderiv ℝ U₃ y (Pi.single 2 1) +
          ((a ^ 2 + lam ^ 2) / (a * lam ^ 3 * y 2)) * U₃ y =
          ((a ^ 2 - 1) * Real.cos (y 1) * y 1) / (2 * lam ^ 3) ∧
        ((1 - a ^ 2) * Real.sin (2 * y 1) / (2 * a * y 2 * lam)) *
            fderiv ℝ U₃ y (Pi.single 1 1) +
          (lam / a) * fderiv ℝ U₃ y (Pi.single 2 1) +
          ((a ^ 2 + lam ^ 2) / (a * lam ^ 3 * y 2)) * U₃ y ≠
          ((a ^ 2 - 1) * Real.cos (y 1) * y 1) / lam ^ 3 := by
  intro a ha y F lam
  let ψ := ellipsoidSphericalMap a
  let x := ψ y
  have hy₃ : 0 < y 2 := by dsimp [y]; norm_num
  have hy₂ : 0 < Real.sin (y 1) := by
    change 0 < Real.sin (Real.pi / 4)
    rw [Real.sin_pi_div_four]
    positivity
  have hxU : x ∈ ellipsoidOpenU₀ := ellipsoidSphericalMap_mem_openU₀ ha hy₃ hy₂
  have hψ_cd : ContDiffAt ℝ ∞ ψ y := (contDiff_ellipsoidSphericalMap a).contDiffAt
  have hψ_fderiv : HasFDerivAt ψ
      ((ellipsoidSphericalMapCLE ha hy₃ hy₂ : (Fin 3 → ℝ) →L[ℝ] EllipsoidAmbient)) y := by
    rw [ellipsoidSphericalMapCLE_coe ha hy₃ hy₂]
    exact hψ_cd.differentiableAt (by simp) |>.hasFDerivAt
  let e := hψ_cd.toOpenPartialHomeomorph ψ hψ_fderiv (by simp)
  let ψ_inv := e.symm
  let U_y : Set (Fin 3 → ℝ) := {q | 0 < q 2 ∧ 0 < Real.sin (q 1)}
  have hU_y : IsOpen U_y :=
    (isOpen_lt continuous_const (continuous_apply 2)).inter
      (isOpen_lt continuous_const (Real.continuous_sin.comp (continuous_apply 1)))
  let V := e.source ∩ U_y
  have hV_open : IsOpen V := e.open_source.inter hU_y
  have hyV : y ∈ V :=
    ⟨hψ_cd.mem_toOpenPartialHomeomorph_source hψ_fderiv (by simp), hy₃, hy₂⟩
  let W := e '' V
  have hW_open : IsOpen W := e.isOpen_image_of_subset_source hV_open Set.inter_subset_left
  have hxW : x ∈ W := ⟨y, hyV, rfl⟩
  have hW_prop : ∀ w ∈ W, ψ_inv w ∈ U_y ∧ ContDiffAt ℝ ∞ ψ_inv w := by
    rintro w ⟨q, ⟨hq_src, hq_U⟩, rfl⟩
    have hq_target : e q ∈ e.target := e.mapsTo hq_src
    have hq_inv : e.symm (e q) = q := e.left_inv hq_src
    have hq_fd : HasFDerivAt ψ
        ((ellipsoidSphericalMapCLE ha hq_U.1 hq_U.2 : (Fin 3 → ℝ) →L[ℝ] EllipsoidAmbient))
        (e.symm (e q)) := by
      rw [hq_inv, ellipsoidSphericalMapCLE_coe ha hq_U.1 hq_U.2]
      exact (contDiff_ellipsoidSphericalMap a).contDiffAt.differentiableAt (by simp) |>.hasFDerivAt
    exact ⟨hq_inv.symm ▸ hq_U, e.contDiffAt_symm hq_target hq_fd
      (by rw [hq_inv]; exact (contDiff_ellipsoidSphericalMap a).contDiffAt)⟩
  have hright : ∀ᶠ w in 𝓝 x, ψ (ψ_inv w) = w :=
    (hψ_cd.hasStrictFDerivAt hψ_fderiv (by simp)).eventually_right_inverse
  obtain ⟨ρ₀, -, hρ₀_sub⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, EllipsoidAmbient)) x).mem_iff.mp
      (isOpen_ellipsoidOpenU₀.mem_nhds hxU)
  obtain ⟨ρ₁, -, hρ₁_sub⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, EllipsoidAmbient)) x).mem_iff.mp
      (Filter.inter_mem (hW_open.mem_nhds hxW)
        (Filter.inter_mem (isOpen_ellipsoidOpenU₀.mem_nhds hxU)
          (Filter.inter_mem ρ₀.eventuallyEq_one hright)))
  let c : ℝ := (a * ((a ^ 2 - 1) * Real.cos (y 1) * y 1)) / (a ^ 2 + lam ^ 2)
  let U₀ : (Fin 3 → ℝ) → ℝ := fun w ↦ a * w 0 / ellipsoidLambda a (w 1)
  let U₁ : (Fin 3 → ℝ) → ℝ := fun w ↦ -w 1 / Real.sin (w 1)
  let p0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0
  let p1 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1
  have hU₀_cd : ∀ {q : Fin 3 → ℝ}, q ∈ U_y → ContDiffAt ℝ ∞ U₀ q := fun {q} _ ↦ by
    have hrad : 0 < a ^ 2 * Real.cos (q 1) ^ 2 + Real.sin (q 1) ^ 2 := by
      rw [← ellipsoidLambda_sq a (q 1)]
      exact sq_pos_of_pos (ellipsoidLambda_pos ha (q 1))
    have hcd_rad : ContDiff ℝ ∞ (fun w : Fin 3 → ℝ ↦
        a ^ 2 * Real.cos (w 1) ^ 2 + Real.sin (w 1) ^ 2) :=
      (contDiff_const.mul ((Real.contDiff_cos.comp p1.contDiff).pow 2)).add
        ((Real.contDiff_sin.comp p1.contDiff).pow 2)
    have hlam_eq : (fun w : Fin 3 → ℝ ↦ ellipsoidLambda a (w 1)) =
        fun w ↦ Real.sqrt (a ^ 2 * Real.cos (w 1) ^ 2 + Real.sin (w 1) ^ 2) := by
      funext w
      rw [← Real.sqrt_sq (ellipsoidLambda_pos ha (w 1)).le, ellipsoidLambda_sq]
    have hlam_cd : ContDiffAt ℝ ∞ (fun w : Fin 3 → ℝ ↦ ellipsoidLambda a (w 1)) q := by
      rw [hlam_eq]
      exact hcd_rad.contDiffAt.sqrt hrad.ne'
    exact (contDiff_const.mul p0.contDiff).contDiffAt.div hlam_cd
      (ellipsoidLambda_pos ha (q 1)).ne'
  have hU₁_cd : ∀ {q : Fin 3 → ℝ}, q ∈ U_y → ContDiffAt ℝ ∞ U₁ q := fun {q} hq ↦
    p1.contDiff.contDiffAt.neg.div (Real.contDiff_sin.comp p1.contDiff).contDiffAt hq.2.ne'
  let φ₀ : EllipsoidAmbient → ℝ := fun w ↦ ρ₁ w * U₀ (ψ_inv w)
  let φ₁ : EllipsoidAmbient → ℝ := fun w ↦ ρ₁ w * U₁ (ψ_inv w)
  let φ₂ : EllipsoidAmbient → ℝ := fun w ↦ ρ₁ w * c
  have hcd_bump (U_fn : (Fin 3 → ℝ) → ℝ)
      (hU_fn : ∀ {q : Fin 3 → ℝ}, q ∈ U_y → ContDiffAt ℝ ∞ U_fn q) :
      ContDiff ℝ ∞ (fun w ↦ ρ₁ w * U_fn (ψ_inv w)) := by
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : w ∈ tsupport (ρ₁ : EllipsoidAmbient → ℝ)
    · have hρ₁_w : ContDiffAt ℝ ∞ (ρ₁ : EllipsoidAmbient → ℝ) w :=
        contMDiffAt_iff_contDiffAt.mp (ρ₁.contMDiff w)
      obtain ⟨hinv_U, hψ_w⟩ := hW_prop w (hρ₁_sub hw).1
      exact hρ₁_w.mul ((hU_fn hinv_U).comp w hψ_w)
    · have hev : (fun q ↦ ρ₁ q * U_fn (ψ_inv q)) =ᶠ[𝓝 w] 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hw] with q hq
        simp [image_eq_zero_of_notMem_tsupport hq]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hφ₀_cd : ContDiff ℝ ∞ φ₀ := hcd_bump U₀ hU₀_cd
  have hφ₁_cd : ContDiff ℝ ∞ φ₁ := hcd_bump U₁ hU₁_cd
  have hφ₂_cd : ContDiff ℝ ∞ φ₂ := (contMDiff_iff_contDiff.mp ρ₁.contMDiff).mul contDiff_const
  let σ : Fin 3 → Π w : EllipsoidAmbient, TangentSpace 𝓘(ℝ, EllipsoidAmbient) w :=
    fun k ↦ (ρ₀ : EllipsoidAmbient → ℝ) • F.b k
  have hσ_cmd (k : Fin 3) :
      ContMDiff 𝓘(ℝ, EllipsoidAmbient) 𝓘(ℝ, EllipsoidAmbient).tangent ∞ (T% (σ k)) :=
    ρ₀.contMDiff.contMDiffOn.smul_section_of_tsupport
      isOpen_ellipsoidOpenU₀ hρ₀_sub (F.isLocalFrameOn_b.contMDiffOn k)
  let u : Π w : EllipsoidAmbient, TangentSpace 𝓘(ℝ, EllipsoidAmbient) w :=
    φ₀ • σ 0 + φ₁ • σ 1 + φ₂ • σ 2
  have hu_cmd : ContMDiff 𝓘(ℝ, EllipsoidAmbient) 𝓘(ℝ, EllipsoidAmbient).tangent ∞ (T% u) :=
    ((hφ₀_cd.contMDiff.smul_section (hσ_cmd 0)).add_section
      (hφ₁_cd.contMDiff.smul_section (hσ_cmd 1))).add_section
      (hφ₂_cd.contMDiff.smul_section (hσ_cmd 2))
  have hu_repr (w : EllipsoidAmbient) :
      u w = φ₀ w • F.b 0 w + φ₁ w • F.b 1 w + φ₂ w • F.b 2 w := by
    by_cases hw : w ∈ tsupport (ρ₁ : EllipsoidAmbient → ℝ)
    · have hρ₀_1 : ρ₀ w = 1 := (hρ₁_sub hw).2.2.1
      change φ₀ w • (ρ₀ w • F.b 0 w) + φ₁ w • (ρ₀ w • F.b 1 w) +
          φ₂ w • (ρ₀ w • F.b 2 w) = _
      simp [hρ₀_1]
    · have h0 : ρ₁ w = 0 := image_eq_zero_of_notMem_tsupport hw
      change φ₀ w • (ρ₀ w • F.b 0 w) + φ₁ w • (ρ₀ w • F.b 1 w) +
          φ₂ w • (ρ₀ w • F.b 2 w) = _
      simp [φ₀, φ₁, φ₂, h0]
  have hev_nhds : ∀ᶠ w in 𝓝 y, ψ w ∈ ellipsoidOpenU₀ ∧ ρ₁ (ψ w) = 1 ∧ ψ_inv (ψ w) = w := by
    have hpre : ∀ᶠ w in 𝓝 y, ψ w ∈ ellipsoidOpenU₀ ∩ {q : EllipsoidAmbient | ρ₁ q = 1} := by
      have htend : Tendsto ψ (𝓝 y) (𝓝 x) := hψ_cd.continuousAt.tendsto
      exact htend.eventually
        (Filter.inter_mem (isOpen_ellipsoidOpenU₀.mem_nhds hxU) ρ₁.eventuallyEq_one)
    have hleft := (hψ_cd.hasStrictFDerivAt hψ_fderiv (by simp)).eventually_left_inverse
    filter_upwards [hpre, hleft] with w ⟨hwU, hρ1⟩ hinv
    exact ⟨hwU, hρ1, hinv⟩
  have hu_comp (w : Fin 3 → ℝ) (hwU : ψ w ∈ ellipsoidOpenU₀) (hρ1 : ρ₁ (ψ w) = 1)
      (hinv : ψ_inv (ψ w) = w) :
      inner ℝ (F.b 0 (ψ w)) (u (ψ w)) = U₀ w ∧
        inner ℝ (F.b 1 (ψ w)) (u (ψ w)) = U₁ w ∧
        inner ℝ (F.b 2 (ψ w)) (u (ψ w)) = c := by
    rw [hu_repr (ψ w)]
    have h00 : inner ℝ (F.b 0 (ψ w)) (F.b 0 (ψ w)) = 1 := by simpa using F.b_inner hwU 0 0
    have h01 : inner ℝ (F.b 0 (ψ w)) (F.b 1 (ψ w)) = 0 := by simpa using F.b_inner hwU 0 1
    have h02 : inner ℝ (F.b 0 (ψ w)) (F.b 2 (ψ w)) = 0 := by simpa using F.b_inner hwU 0 2
    have h10 : inner ℝ (F.b 1 (ψ w)) (F.b 0 (ψ w)) = 0 := by simpa using F.b_inner hwU 1 0
    have h11 : inner ℝ (F.b 1 (ψ w)) (F.b 1 (ψ w)) = 1 := by simpa using F.b_inner hwU 1 1
    have h12 : inner ℝ (F.b 1 (ψ w)) (F.b 2 (ψ w)) = 0 := by simpa using F.b_inner hwU 1 2
    have h20 : inner ℝ (F.b 2 (ψ w)) (F.b 0 (ψ w)) = 0 := by simpa using F.b_inner hwU 2 0
    have h21 : inner ℝ (F.b 2 (ψ w)) (F.b 1 (ψ w)) = 0 := by simpa using F.b_inner hwU 2 1
    have h22 : inner ℝ (F.b 2 (ψ w)) (F.b 2 (ψ w)) = 1 := by simpa using F.b_inner hwU 2 2
    simp only [inner_add_right, real_inner_smul_right, h00, h01, h02, h10, h11, h12,
      h20, h21, h22, mul_one, mul_zero, add_zero, zero_add]
    refine ⟨?_, ?_, ?_⟩
    · change ρ₁ (ψ w) * U₀ (ψ_inv (ψ w)) = U₀ w; rw [hρ1, one_mul, hinv]
    · change ρ₁ (ψ w) * U₁ (ψ_inv (ψ w)) = U₁ w; rw [hρ1, one_mul, hinv]
    · change ρ₁ (ψ w) * c = c; rw [hρ1, one_mul]
  have hu0 : ∀ᶠ w in 𝓝 y,
      inner ℝ (F.b 0 (ψ w)) (u (ψ w)) = a * w 0 / ellipsoidLambda a (w 1) :=
    hev_nhds.mono fun w ⟨hwU, hρ1, hinv⟩ ↦ (hu_comp w hwU hρ1 hinv).1
  have hu1 : ∀ᶠ w in 𝓝 y, inner ℝ (F.b 1 (ψ w)) (u (ψ w)) = -w 1 / Real.sin (w 1) :=
    hev_nhds.mono fun w ⟨hwU, hρ1, hinv⟩ ↦ (hu_comp w hwU hρ1 hinv).2.1
  let U₃ : (Fin 3 → ℝ) → ℝ := fun w ↦ inner ℝ (F.b 2 (ψ w)) (u (ψ w))
  have hU₃_ev : U₃ =ᶠ[𝓝 y] fun _ ↦ c :=
    hev_nhds.mono fun w ⟨hwU, hρ1, hinv⟩ ↦ (hu_comp w hwU hρ1 hinv).2.2
  have hU₃y : U₃ y = c := hU₃_ev.self_of_nhds
  have hdU₃ : fderiv ℝ U₃ y = 0 := by rw [hU₃_ev.fderiv_eq]; exact fderiv_const_apply c
  have hy2_val : y 2 = 2 := rfl
  have hlam_pos : 0 < lam := ellipsoidLambda_pos ha (y 1)
  have hden_pos : 0 < a ^ 2 + lam ^ 2 := by positivity
  have hlhs :
      ((1 - a ^ 2) * Real.sin (2 * y 1) / (2 * a * y 2 * lam)) * fderiv ℝ U₃ y (Pi.single 1 1) +
        (lam / a) * fderiv ℝ U₃ y (Pi.single 2 1) +
        ((a ^ 2 + lam ^ 2) / (a * lam ^ 3 * y 2)) * U₃ y =
      ((a ^ 2 - 1) * Real.cos (y 1) * y 1) / (2 * lam ^ 3) := by
    rw [hdU₃, zero_apply, zero_apply, hU₃y]
    simp only [mul_zero, zero_add, c, hy2_val]
    have ha_ne : a ≠ 0 := ha.ne'
    have hlam_ne : lam ≠ 0 := hlam_pos.ne'
    have hden_ne : a ^ 2 + lam ^ 2 ≠ 0 := hden_pos.ne'
    field_simp [ha_ne, hlam_ne, hden_ne]
  have hrhs_eq : ((a ^ 2 - 1) * Real.cos (y 1) * y 1) / (y 2 * lam ^ 3) =
      ((a ^ 2 - 1) * Real.cos (y 1) * y 1) / (2 * lam ^ 3) := by
    rw [hy2_val]
  have hdiv : divergence 𝓘(ℝ, EllipsoidAmbient) u (ψ y) = 0 :=
    (ellipsoid_divFree_ambient_pde ha y hy₃ hy₂ hu_cmd hu0 hu1).mpr (hlhs.trans hrhs_eq.symm)
  have hne :
      ((1 - a ^ 2) * Real.sin (2 * y 1) / (2 * a * y 2 * lam)) * fderiv ℝ U₃ y (Pi.single 1 1) +
        (lam / a) * fderiv ℝ U₃ y (Pi.single 2 1) +
        ((a ^ 2 + lam ^ 2) / (a * lam ^ 3 * y 2)) * U₃ y ≠
      ((a ^ 2 - 1) * Real.cos (y 1) * y 1) / lam ^ 3 := by
    rw [hlhs]
    have hy1_pos : 0 < y 1 := by change (0 : ℝ) < Real.pi / 4; positivity
    have hcos_pos : 0 < Real.cos (y 1) := by
      change 0 < Real.cos (Real.pi / 4)
      rw [Real.cos_pi_div_four]
      positivity
    have ha1_pos : 0 < a ^ 2 - 1 := by dsimp [a]; norm_num
    have hnum_pos : 0 < (a ^ 2 - 1) * Real.cos (y 1) * y 1 :=
      mul_pos (mul_pos ha1_pos hcos_pos) hy1_pos
    have hlam3_pos : 0 < lam ^ 3 := pow_pos hlam_pos 3
    have hlt : ((a ^ 2 - 1) * Real.cos (y 1) * y 1) / (2 * lam ^ 3) <
        ((a ^ 2 - 1) * Real.cos (y 1) * y 1) / lam ^ 3 := by
      rw [div_lt_div_iff₀ (by positivity) hlam3_pos]
      nlinarith
    exact hlt.ne
  exact ⟨u, hu_cmd, hu0, hu1, hdiv, hlhs, hne⟩

end DivFreeExamples

/-! ### 3. Section 4 Decoupled Curl PDE System (`laplace.tex`, lines 530–538) -/

section CurlExamples

/-- **Decoupled normal-derivative curl PDEs at `ψ(y)` (`laplace.tex`, lines 530–538)**:
since `t₁₂ = 0` and `γ₃ = 0` on the biaxial ellipsoid, `b³(u¹) = t₁₁ u¹ + (t₁₂ - γ₃) u²` and
`b³(u²) = (t₁₂ + γ₃) u¹ + t₂₂ u²` decouple in spherical coordinates `(y₁, y₂, y₃)` into two
independent transport equations for `U₁ = u¹ ∘ ψ` and `U₂ = u² ∘ ψ`. -/
theorem ellipsoid_curl_normalDeriv_pde_at_sphericalMap {a : ℝ} (ha : 0 < a) (y : Fin 3 → ℝ)
    (hy₃ : 0 < y 2) (hy₂ : 0 < Real.sin (y 1))
    {u : Π x : EllipsoidAmbient, TangentSpace 𝓘(ℝ, EllipsoidAmbient) x}
    (hu : ContMDiff 𝓘(ℝ, EllipsoidAmbient) 𝓘(ℝ, EllipsoidAmbient).tangent ∞ (T% u)) :
    let F := ellipsoidAdaptedFrame ha
    let ψ := ellipsoidSphericalMap a
    let lam := ellipsoidLambda a (y 1)
    let U₀ : (Fin 3 → ℝ) → ℝ := fun w ↦ inner ℝ (F.b 0 (ψ w)) (u (ψ w))
    let U₁ : (Fin 3 → ℝ) → ℝ := fun w ↦ inner ℝ (F.b 1 (ψ w)) (u (ψ w))
    (mvfderiv 𝓘(ℝ, EllipsoidAmbient) (fun q ↦ inner ℝ (F.b 0 q) (u q)) (ψ y) (F.b 2 (ψ y)) =
        F.t₁₁ (ψ y) * U₀ y + (F.t₁₂ (ψ y) - F.gamma 2 (ψ y)) * U₁ y ↔
      ((1 - a ^ 2) * Real.sin (2 * y 1) / (2 * a * y 2 * lam)) *
          fderiv ℝ U₀ y (Pi.single 1 1) +
        (lam / a) * fderiv ℝ U₀ y (Pi.single 2 1) =
        -(1 / (a * lam * y 2)) * U₀ y) ∧
      (mvfderiv 𝓘(ℝ, EllipsoidAmbient) (fun q ↦ inner ℝ (F.b 1 q) (u q)) (ψ y) (F.b 2 (ψ y)) =
        (F.t₁₂ (ψ y) + F.gamma 2 (ψ y)) * U₀ y + F.t₂₂ (ψ y) * U₁ y ↔
      ((1 - a ^ 2) * Real.sin (2 * y 1) / (2 * a * y 2 * lam)) *
          fderiv ℝ U₁ y (Pi.single 1 1) +
        (lam / a) * fderiv ℝ U₁ y (Pi.single 2 1) =
        -(a / (lam ^ 3 * y 2)) * U₁ y) := by
  intro F ψ lam U₀ U₁
  have hyU : ψ y ∈ ellipsoidOpenU₀ := ellipsoidSphericalMap_mem_openU₀ ha hy₃ hy₂
  have hφ_md (k : Fin 3) :
      DifferentiableAt ℝ (fun q ↦ inner ℝ (F.b k q) (u q)) (ψ y) := by
    have hcmd : ContMDiffWithinAt 𝓘(ℝ, EllipsoidAmbient) 𝓘(ℝ) ∞
        (fun q ↦ inner ℝ (F.b k q) (u q)) ellipsoidOpenU₀ (ψ y) :=
      ContMDiffWithinAt.inner_bundle (IB := 𝓘(ℝ, EllipsoidAmbient))
        (F.isLocalFrameOn_b.contMDiffOn k (ψ y) hyU)
        (hu.contMDiffOn (ψ y) hyU)
    exact (contMDiffAt_iff_contDiffAt.mp
      (hcmd.contMDiffAt (isOpen_ellipsoidOpenU₀.mem_nhds hyU))).differentiableAt (by simp)
  obtain ⟨ht11, ht22, ht12, _, _, _, hγ2, _, _⟩ :=
    ellipsoid_frameCoeffs_sphericalMap ha hy₃ hy₂
  have h0 := (mvfderiv_sphericalMap_b ha hy₃ hy₂ (hφ_md 0)).2.2
  have h1 := (mvfderiv_sphericalMap_b ha hy₃ hy₂ (hφ_md 1)).2.2
  rw [h0, h1, ht11, ht12, ht22, hγ2]
  dsimp only [U₀, U₁, ψ, lam, Function.comp_def]
  constructor
  · have hrhs : -1 / (a * y 2 * ellipsoidLambda a (y 1)) *
          inner ℝ (F.b 0 (ellipsoidSphericalMap a y)) (u (ellipsoidSphericalMap a y)) +
        (0 - 0) * inner ℝ (F.b 1 (ellipsoidSphericalMap a y)) (u (ellipsoidSphericalMap a y)) =
        -(1 / (a * ellipsoidLambda a (y 1) * y 2)) *
          inner ℝ (F.b 0 (ellipsoidSphericalMap a y)) (u (ellipsoidSphericalMap a y)) := by
      ring
    rw [hrhs]
  · have hrhs : (0 + 0) *
          inner ℝ (F.b 0 (ellipsoidSphericalMap a y)) (u (ellipsoidSphericalMap a y)) +
        -a / (y 2 * ellipsoidLambda a (y 1) ^ 3) *
          inner ℝ (F.b 1 (ellipsoidSphericalMap a y)) (u (ellipsoidSphericalMap a y)) =
        -(a / (ellipsoidLambda a (y 1) ^ 3 * y 2)) *
          inner ℝ (F.b 1 (ellipsoidSphericalMap a y)) (u (ellipsoidSphericalMap a y)) := by
      ring
    rw [hrhs]

/-- **Decoupled curl compatibility along `Ellipsoid ha ha one_pos` (`laplace.tex`, lines 530–538)**:
at `p = ellipsoidSphericalChart ha z`, `curl(u)(f p) = rot(v)(p) b³(f p)` decouples into two
independent PDEs for `U₁ = u¹ ∘ ψ` and `U₂ = u² ∘ ψ` at `y = ![z₀, z₁, 1]`. -/
theorem ellipsoid_curl_decoupled_pde {a : ℝ} (ha : 0 < a) (z : EuclideanSpace ℝ (Fin 2))
    (hz : 0 < Real.sin (z 1))
    (o : Manifold.Orientation (𝓡 2) (Ellipsoid ha ha one_pos) (Fin 2))
    (o₀ : Manifold.Orientation 𝓘(ℝ, EllipsoidAmbient) EllipsoidAmbient (Fin 3))
    (ho : riemannianVolumeForm o (ellipsoidSphericalChart ha z) =
      (ellipsoidAdaptedFrame ha).surfVol (ellipsoidSphericalChart ha z))
    (ho₀ : riemannianVolumeForm o₀ (ellipsoidCoe (ellipsoidSphericalChart ha z)) =
      (ellipsoidAdaptedFrame ha).ambientVol (ellipsoidCoe (ellipsoidSphericalChart ha z)))
    {u : Π x : EllipsoidAmbient, TangentSpace 𝓘(ℝ, EllipsoidAmbient) x}
    (hu : ContMDiff 𝓘(ℝ, EllipsoidAmbient) 𝓘(ℝ, EllipsoidAmbient).tangent ∞ (T% u))
    {v : Π q : Ellipsoid ha ha one_pos, TangentSpace (𝓡 2) q}
    (hrel : ∀ q ∈ ellipsoidOpenU ha,
      mfderiv (𝓡 2) 𝓘(ℝ, EllipsoidAmbient) ellipsoidCoe q (v q) = u (ellipsoidCoe q)) :
    let F := ellipsoidAdaptedFrame ha
    let p := ellipsoidSphericalChart ha z
    let y : Fin 3 → ℝ := ![z 0, z 1, 1]
    let lam := ellipsoidLambda a (z 1)
    let U₀ : (Fin 3 → ℝ) → ℝ := fun w ↦
      inner ℝ (F.b 0 (ellipsoidSphericalMap a w)) (u (ellipsoidSphericalMap a w))
    let U₁ : (Fin 3 → ℝ) → ℝ := fun w ↦
      inner ℝ (F.b 1 (ellipsoidSphericalMap a w)) (u (ellipsoidSphericalMap a w))
    curl3D o₀ u (ellipsoidCoe p) = rot2D o v p • F.b 2 (ellipsoidCoe p) ↔
      ((1 - a ^ 2) * Real.sin (2 * z 1) / (2 * a * lam)) * fderiv ℝ U₀ y (Pi.single 1 1) +
          (lam / a) * fderiv ℝ U₀ y (Pi.single 2 1) =
        -(1 / (a * lam)) * U₀ y ∧
      ((1 - a ^ 2) * Real.sin (2 * z 1) / (2 * a * lam)) * fderiv ℝ U₁ y (Pi.single 1 1) +
          (lam / a) * fderiv ℝ U₁ y (Pi.single 2 1) =
        -(a / lam ^ 3) * U₁ y := by
  intro F p y lam U₀ U₁
  have hp : p ∈ ellipsoidOpenU ha := ellipsoidSphericalChart_mem_openU ha hz
  have hf : IsIsometricImmersion (𝓡 2) 𝓘(ℝ, EllipsoidAmbient) ∞
      (ellipsoidCoe (hA := ha) (hB := ha) (hC := one_pos)) :=
    isIsometricImmersion_ellipsoidCoe ha ha one_pos
  have hx_eq : ellipsoidCoe (hA := ha) (hB := ha) (hC := one_pos) p = ellipsoidSphericalMap a y :=
    ellipsoidCoe_sphericalChart ha z
  have hxU : ellipsoidCoe (hA := ha) (hB := ha) (hC := one_pos) p ∈ ellipsoidOpenU₀ :=
    (mem_ellipsoidOpenU_iff ha p).mp hp
  have hγ2 : F.gamma 2 (ellipsoidCoe p) = 0 := ellipsoid_gamma_two_eq_zero ha hxU
  have hcurl := F.curl3D_eq_rot2D_smul_b2_iff_of_gamma_two_eq_zero o o₀ hp hf ho ho₀ hγ2
    (hu (ellipsoidCoe p)) hrel
  have hpde := ellipsoid_curl_normalDeriv_pde_at_sphericalMap ha y one_pos hz hu
  have ht12 : F.t₁₂ (ellipsoidCoe p) = 0 := ellipsoid_t12_eq_zero ha hxU
  have hy1 : y 1 = z 1 := rfl
  have hy2 : y 2 = 1 := rfl
  have h0' : mvfderiv 𝓘(ℝ, EllipsoidAmbient) (fun q ↦ inner ℝ (F.b 0 q) (u q))
        (ellipsoidCoe p) (F.b 2 (ellipsoidCoe p)) =
      F.t₁₁ (ellipsoidCoe p) * inner ℝ (F.b 0 (ellipsoidCoe p)) (u (ellipsoidCoe p)) +
        F.t₁₂ (ellipsoidCoe p) * inner ℝ (F.b 1 (ellipsoidCoe p)) (u (ellipsoidCoe p)) ↔
      ((1 - a ^ 2) * Real.sin (2 * z 1) / (2 * a * lam)) * fderiv ℝ U₀ y (Pi.single 1 1) +
          (lam / a) * fderiv ℝ U₀ y (Pi.single 2 1) = -(1 / (a * lam)) * U₀ y := by
    have h0 := hpde.1
    dsimp only at h0
    dsimp only [U₀, lam, F] at h0 ⊢
    rw [← hx_eq] at h0 ⊢
    rw [ht12, zero_mul, add_zero] at ⊢
    rw [ht12, hγ2, sub_zero, zero_mul, add_zero] at h0
    simp only [y, hy1, hy2, mul_one] at h0 ⊢
    exact h0
  have h1' : mvfderiv 𝓘(ℝ, EllipsoidAmbient) (fun q ↦ inner ℝ (F.b 1 q) (u q))
        (ellipsoidCoe p) (F.b 2 (ellipsoidCoe p)) =
      F.t₁₂ (ellipsoidCoe p) * inner ℝ (F.b 0 (ellipsoidCoe p)) (u (ellipsoidCoe p)) +
        F.t₂₂ (ellipsoidCoe p) * inner ℝ (F.b 1 (ellipsoidCoe p)) (u (ellipsoidCoe p)) ↔
      ((1 - a ^ 2) * Real.sin (2 * z 1) / (2 * a * lam)) * fderiv ℝ U₁ y (Pi.single 1 1) +
          (lam / a) * fderiv ℝ U₁ y (Pi.single 2 1) = -(a / lam ^ 3) * U₁ y := by
    have h1 := hpde.2
    dsimp only at h1
    dsimp only [U₁, lam, F] at h1 ⊢
    rw [← hx_eq] at h1 ⊢
    rw [ht12, zero_mul, zero_add] at ⊢
    rw [ht12, hγ2, add_zero, zero_mul, zero_add] at h1
    simp only [y, hy1, hy2, mul_one] at h1 ⊢
    exact h1
  exact hcurl.trans (and_congr h0' h1')

end CurlExamples

/-! ### 4. Leading Second-Order Symbol of `c_j = ⟪Δ_B u, b^j⟫` (`laplace.tex`, lines 316–322) -/

section PrincipalSymbol

private lemma fderiv_second_apply_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : E → ℝ} {y : E} (hU : ContDiffAt ℝ 2 U y) (u v : E) :
    fderiv ℝ (fun w ↦ fderiv ℝ U w v) y u = fderiv ℝ (fderiv ℝ U) y u v :=
  fderiv_clm_apply_const_apply
    ((hU.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)) v u

/-- Exact spherical-coordinate expansion of the leading second-order quadratic form
`∑ k : Fin 3, b^k(b^k(U))` (frozen at `y = ![z₀, z₁, 1]`, `laplace.tex`, lines 316–322). -/
theorem ellipsoid_principalSymbol_c_eq {a : ℝ} (ha : 0 < a) (z₀ z₁ : ℝ) (hz : 0 < Real.sin z₁)
    {U : (Fin 3 → ℝ) → ℝ} (hU : ContDiff ℝ 2 U) :
    let y : Fin 3 → ℝ := ![z₀, z₁, 1]
    let e0 : Fin 3 → ℝ := Pi.single 0 1
    let e1 : Fin 3 → ℝ := Pi.single 1 1
    let e2 : Fin 3 → ℝ := Pi.single 2 1
    (∑ k : Fin 3,
        fderiv ℝ (fun w ↦ fderiv ℝ U w (ellipsoidCoordFrameKehys a y k)) y
          (ellipsoidCoordFrameKehys a y k)) =
      (1 / (a ^ 2 * Real.sin z₁ ^ 2)) * fderiv ℝ (fun w ↦ fderiv ℝ U w e0) y e0 +
        (ellipsoidHatLambda a z₁ ^ 2 / a ^ 2) * fderiv ℝ (fun w ↦ fderiv ℝ U w e1) y e1 +
        ((1 - a ^ 2) * Real.sin (2 * z₁) / a ^ 2) * fderiv ℝ (fun w ↦ fderiv ℝ U w e2) y e1 +
        (ellipsoidLambda a z₁ ^ 2 / a ^ 2) * fderiv ℝ (fun w ↦ fderiv ℝ U w e2) y e2 := by
  intro y e0 e1 e2
  have hUy : ContDiffAt ℝ 2 U y := hU.contDiffAt
  dsimp only [e0, e1, e2]
  have hsymm : fderiv ℝ (fderiv ℝ U) y (Pi.single 1 1) (Pi.single 2 1) =
      fderiv ℝ (fderiv ℝ U) y (Pi.single 2 1) (Pi.single 1 1) :=
    (hUy.isSymmSndFDerivAt (by simp)).eq _ _
  simp only [Fin.sum_univ_three, fderiv_second_apply_const hUy]
  obtain ⟨hV0, hV1, hV2⟩ := ellipsoidCoordFrameKehys_eq ha (y := y) one_pos hz
  have hy1 : y 1 = z₁ := rfl
  have hy2 : y 2 = 1 := rfl
  simp only [hy1, hy2, mul_one, one_mul] at hV0 hV1 hV2
  rw [hV0, hV1, hV2]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsymm]
  have ha_ne : a ≠ 0 := ha.ne'
  have hs_ne : Real.sin z₁ ≠ 0 := hz.ne'
  have hlam_ne : ellipsoidLambda a z₁ ≠ 0 := (ellipsoidLambda_pos ha z₁).ne'
  have hlam2 : ellipsoidLambda a z₁ ^ 2 = a ^ 2 * Real.cos z₁ ^ 2 + Real.sin z₁ ^ 2 :=
    ellipsoidLambda_sq a z₁
  have hhat2 : ellipsoidHatLambda a z₁ ^ 2 = a ^ 2 * Real.sin z₁ ^ 2 + Real.cos z₁ ^ 2 :=
    ellipsoidHatLambda_sq a z₁
  have htrig : Real.cos z₁ ^ 2 + Real.sin z₁ ^ 2 = 1 := Real.cos_sq_add_sin_sq z₁
  have hmul : ellipsoidLambda a z₁ ^ 2 * ellipsoidHatLambda a z₁ ^ 2 =
      a ^ 2 + (1 - a ^ 2) ^ 2 * Real.sin z₁ ^ 2 * Real.cos z₁ ^ 2 := by
    rw [hlam2, hhat2]
    linear_combination a ^ 2 * (Real.cos z₁ ^ 2 + Real.sin z₁ ^ 2 + 1) * htrig
  have hc2 : (1 / ellipsoidLambda a z₁) * (1 / ellipsoidLambda a z₁) +
      ((1 - a ^ 2) * Real.sin (2 * z₁) / (2 * a * ellipsoidLambda a z₁)) *
        ((1 - a ^ 2) * Real.sin (2 * z₁) / (2 * a * ellipsoidLambda a z₁)) =
      ellipsoidHatLambda a z₁ ^ 2 / a ^ 2 := by
    rw [Real.sin_two_mul]
    field_simp [ha_ne, hlam_ne]
    linear_combination -hmul
  have hc0 : (1 / (a * Real.sin z₁)) * (1 / (a * Real.sin z₁)) = 1 / (a ^ 2 * Real.sin z₁ ^ 2) := by
    field_simp [ha_ne, hs_ne]
  have hc23 : ((1 - a ^ 2) * Real.sin (2 * z₁) / (2 * a * ellipsoidLambda a z₁)) *
        (ellipsoidLambda a z₁ / a) +
      (ellipsoidLambda a z₁ / a) *
        ((1 - a ^ 2) * Real.sin (2 * z₁) / (2 * a * ellipsoidLambda a z₁)) =
      (1 - a ^ 2) * Real.sin (2 * z₁) / a ^ 2 := by
    field_simp [ha_ne, hlam_ne]; ring
  have hc3 : (ellipsoidLambda a z₁ / a) * (ellipsoidLambda a z₁ / a) =
      ellipsoidLambda a z₁ ^ 2 / a ^ 2 := by
    field_simp [ha_ne]
  linear_combination
    fderiv ℝ (fderiv ℝ U) y (Pi.single 0 1) (Pi.single 0 1) * hc0 +
    fderiv ℝ (fderiv ℝ U) y (Pi.single 1 1) (Pi.single 1 1) * hc2 +
    fderiv ℝ (fderiv ℝ U) y (Pi.single 2 1) (Pi.single 1 1) * hc23 +
    fderiv ℝ (fderiv ℝ U) y (Pi.single 2 1) (Pi.single 2 1) * hc3

/-- When `φ : EllipsoidAmbient → ℝ` is `C²` at `x = ψ(y)` (`y = ![z₀, z₁, 1]`) with `dφ(x) = 0`,
the trace `∑ k : Fin 3, hessian φ x (b^k x) (b^k x)` matches `ellipsoid_principalSymbol_c_eq`
applied to `φ ∘ ψ`. -/
theorem ellipsoid_hessian_sum_eq_principalSymbol {a : ℝ} (ha : 0 < a) (z₀ z₁ : ℝ)
    (hz : 0 < Real.sin z₁) {φ : EllipsoidAmbient → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hdφ : fderiv ℝ φ (ellipsoidSphericalMap a ![z₀, z₁, 1]) = 0) :
    let y : Fin 3 → ℝ := ![z₀, z₁, 1]
    let x := ellipsoidSphericalMap a y
    let U := φ ∘ ellipsoidSphericalMap a
    let e0 : Fin 3 → ℝ := Pi.single 0 1
    let e1 : Fin 3 → ℝ := Pi.single 1 1
    let e2 : Fin 3 → ℝ := Pi.single 2 1
    (∑ k : Fin 3, hessian 𝓘(ℝ, EllipsoidAmbient) φ x
        ((ellipsoidAdaptedFrame ha).b k x) ((ellipsoidAdaptedFrame ha).b k x)) =
      (1 / (a ^ 2 * Real.sin z₁ ^ 2)) * fderiv ℝ (fun w ↦ fderiv ℝ U w e0) y e0 +
        (ellipsoidHatLambda a z₁ ^ 2 / a ^ 2) * fderiv ℝ (fun w ↦ fderiv ℝ U w e1) y e1 +
        ((1 - a ^ 2) * Real.sin (2 * z₁) / a ^ 2) * fderiv ℝ (fun w ↦ fderiv ℝ U w e2) y e1 +
        (ellipsoidLambda a z₁ ^ 2 / a ^ 2) * fderiv ℝ (fun w ↦ fderiv ℝ U w e2) y e2 := by
  intro y x U e0 e1 e2
  have hU : ContDiff ℝ 2 U := hφ.comp ((contDiff_ellipsoidSphericalMap a).of_le (by simp))
  have hψ2 : ContDiffAt ℝ 2 (ellipsoidSphericalMap a) y :=
    ((contDiff_ellipsoidSphericalMap a).of_le (by simp)).contDiffAt
  have hterm (k : Fin 3) :
      hessian 𝓘(ℝ, EllipsoidAmbient) φ x ((ellipsoidAdaptedFrame ha).b k x)
          ((ellipsoidAdaptedFrame ha).b k x) =
        fderiv ℝ (fun w ↦ fderiv ℝ U w (ellipsoidCoordFrameKehys a y k)) y
          (ellipsoidCoordFrameKehys a y k) := by
    rw [hessian_ambient_eq_fderiv hφ.contDiffAt, ellipsoidAdaptedFrame_b_apply,
      ← fderiv_ellipsoidSphericalMap_kehys ha (y := y) one_pos hz k,
      ← fderiv_comp_second_of_fderiv_eq_zero hψ2 hφ.contDiffAt hdφ]
  simp_rw [hterm]
  exact ellipsoid_principalSymbol_c_eq ha z₀ z₁ hz hU

/-- Pushforward test-function realization of the leading second-order symbol of `c_j` at
`p = ellipsoidSphericalChart ha z`: for arbitrary symmetric-Hessian coefficients `c₁₁, c₂₂, c₂₃,
c₃₃`, there exists a smooth ambient vector field `u = φ • b^j` with `φ(f p) = 0`, `dφ(f p) = 0`,
and `c_j = inner ℝ (F.b j.castSucc (f p)) (bochnerLaplacian _ u (f p))` having the exact four
coefficients `1/(a² sin² z₂)`, `λ̂²/a²`, `(1 - a²) sin(2 z₂)/a²`, and `λ²/a²`. -/
theorem ellipsoid_c_testFunction_principalSymbol {a : ℝ} (ha : 0 < a)
    (z : EuclideanSpace ℝ (Fin 2)) (hz : 0 < Real.sin (z 1)) (j : Fin 2)
    (c₁₁ c₂₂ c₂₃ c₃₃ : ℝ) :
    ∃ (φ : EllipsoidAmbient → ℝ)
      (u : Π x : EllipsoidAmbient, TangentSpace 𝓘(ℝ, EllipsoidAmbient) x),
      ContDiff ℝ ∞ φ ∧
      ContMDiff 𝓘(ℝ, EllipsoidAmbient) 𝓘(ℝ, EllipsoidAmbient).tangent ∞ (T% u) ∧
      (∀ x ∈ ellipsoidOpenU₀, u x = φ x • (ellipsoidAdaptedFrame ha).b j.castSucc x) ∧
      φ (ellipsoidCoe (ellipsoidSphericalChart ha z)) = 0 ∧
      fderiv ℝ φ (ellipsoidCoe (ellipsoidSphericalChart ha z)) = 0 ∧
      inner ℝ ((ellipsoidAdaptedFrame ha).b j.castSucc
          (ellipsoidCoe (ellipsoidSphericalChart ha z)))
        (bochnerLaplacian 𝓘(ℝ, EllipsoidAmbient) u
          (ellipsoidCoe (ellipsoidSphericalChart ha z))) =
        (1 / (a ^ 2 * Real.sin (z 1) ^ 2)) * c₁₁ +
          (ellipsoidHatLambda a (z 1) ^ 2 / a ^ 2) * c₂₂ +
          ((1 - a ^ 2) * Real.sin (2 * z 1) / a ^ 2) * c₂₃ +
          (ellipsoidLambda a (z 1) ^ 2 / a ^ 2) * c₃₃ := by
  let F := ellipsoidAdaptedFrame ha
  let p := ellipsoidSphericalChart ha z
  let y : Fin 3 → ℝ := ![z 0, z 1, 1]
  let x := ellipsoidCoe (hA := ha) (hB := ha) (hC := one_pos) p
  have hx_eq : x = ellipsoidSphericalMap a y := ellipsoidCoe_sphericalChart ha z
  have hxU : x ∈ ellipsoidOpenU₀ := hx_eq ▸ ellipsoidSphericalMap_mem_openU₀ ha one_pos hz
  have hψ_cd : ContDiffAt ℝ ∞ (ellipsoidSphericalMap a) y :=
    (contDiff_ellipsoidSphericalMap a).contDiffAt
  have hψ_fderiv : HasFDerivAt (ellipsoidSphericalMap a)
      ((ellipsoidSphericalMapCLE ha (y := y) one_pos hz :
        (Fin 3 → ℝ) →L[ℝ] EllipsoidAmbient)) y := by
    rw [ellipsoidSphericalMapCLE_coe ha one_pos hz]
    exact hψ_cd.differentiableAt (by simp) |>.hasFDerivAt
  let e := hψ_cd.toOpenPartialHomeomorph (ellipsoidSphericalMap a) hψ_fderiv (by simp)
  let ψ_inv := e.symm
  let U_y : Set (Fin 3 → ℝ) := {q | 0 < q 2 ∧ 0 < Real.sin (q 1)}
  have hU_y : IsOpen U_y :=
    (isOpen_lt continuous_const (continuous_apply 2)).inter
      (isOpen_lt continuous_const (Real.continuous_sin.comp (continuous_apply 1)))
  let V := e.source ∩ U_y
  have hV_open : IsOpen V := e.open_source.inter hU_y
  have hyV : y ∈ V :=
    ⟨hψ_cd.mem_toOpenPartialHomeomorph_source hψ_fderiv (by simp), one_pos, hz⟩
  let W := e '' V
  have hW_open : IsOpen W := e.isOpen_image_of_subset_source hV_open Set.inter_subset_left
  have hxW : x ∈ W := ⟨y, hyV, hx_eq.symm⟩
  have hW_cd : ∀ w ∈ W, ContDiffAt ℝ ∞ ψ_inv w := by
    rintro w ⟨q, ⟨hq_src, hq₃, hq₂⟩, rfl⟩
    have hq_target : e q ∈ e.target := e.mapsTo hq_src
    have hq_inv : e.symm (e q) = q := e.left_inv hq_src
    have hq_fd : HasFDerivAt (ellipsoidSphericalMap a)
        ((ellipsoidSphericalMapCLE ha hq₃ hq₂ : (Fin 3 → ℝ) →L[ℝ] EllipsoidAmbient))
        (e.symm (e q)) := by
      rw [hq_inv, ellipsoidSphericalMapCLE_coe ha hq₃ hq₂]
      exact (contDiff_ellipsoidSphericalMap a).contDiffAt.differentiableAt (by simp) |>.hasFDerivAt
    exact e.contDiffAt_symm hq_target hq_fd
      (by rw [hq_inv]; exact (contDiff_ellipsoidSphericalMap a).contDiffAt)
  have hright : ∀ᶠ w in 𝓝 x, ellipsoidSphericalMap a (ψ_inv w) = w := by
    rw [hx_eq]
    exact (hψ_cd.hasStrictFDerivAt hψ_fderiv (by simp)).eventually_right_inverse
  obtain ⟨ρ₀, -, hρ₀_sub⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, EllipsoidAmbient)) x).mem_iff.mp
      (isOpen_ellipsoidOpenU₀.mem_nhds hxU)
  obtain ⟨ρ₁, -, hρ₁_sub⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, EllipsoidAmbient)) x).mem_iff.mp
      (Filter.inter_mem (hW_open.mem_nhds hxW)
        (Filter.inter_mem (isOpen_ellipsoidOpenU₀.mem_nhds hxU)
          (Filter.inter_mem ρ₀.eventuallyEq_one hright)))
  let U : (Fin 3 → ℝ) → ℝ := fun w ↦
    (1 / 2 : ℝ) * c₁₁ * (w 0 - z 0) ^ 2 + (1 / 2 : ℝ) * c₂₂ * (w 1 - z 1) ^ 2 +
      c₂₃ * (w 1 - z 1) * (w 2 - 1) + (1 / 2 : ℝ) * c₃₃ * (w 2 - 1) ^ 2
  have hU_cd : ContDiff ℝ ∞ U := by
    let p0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0
    let p1 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1
    let p2 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2
    exact ((((contDiff_const.mul ((p0.contDiff.sub contDiff_const).pow 2)).add
      (contDiff_const.mul ((p1.contDiff.sub contDiff_const).pow 2))).add
      ((contDiff_const.mul (p1.contDiff.sub contDiff_const)).mul
        (p2.contDiff.sub contDiff_const))).add
      (contDiff_const.mul ((p2.contDiff.sub contDiff_const).pow 2)))
  let φ : EllipsoidAmbient → ℝ := fun w ↦ ρ₁ w * U (ψ_inv w)
  have hφ_cd : ContDiff ℝ ∞ φ := by
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : w ∈ tsupport (ρ₁ : EllipsoidAmbient → ℝ)
    · have hρ₁_w : ContDiffAt ℝ ∞ (ρ₁ : EllipsoidAmbient → ℝ) w :=
        contMDiffAt_iff_contDiffAt.mp (ρ₁.contMDiff w)
      have hψ_w : ContDiffAt ℝ ∞ ψ_inv w := hW_cd w (hρ₁_sub hw).1
      exact hρ₁_w.mul (hU_cd.contDiffAt.comp w hψ_w)
    · have hev : φ =ᶠ[𝓝 w] 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hw] with q hq
        have h0 : ρ₁ q = 0 := image_eq_zero_of_notMem_tsupport hq
        simp [φ, h0]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  let σ : Π w : EllipsoidAmbient, TangentSpace 𝓘(ℝ, EllipsoidAmbient) w :=
    (ρ₀ : EllipsoidAmbient → ℝ) • F.b j.castSucc
  have hσ_cmd : ContMDiff 𝓘(ℝ, EllipsoidAmbient) 𝓘(ℝ, EllipsoidAmbient).tangent ∞ (T% σ) :=
    ρ₀.contMDiff.contMDiffOn.smul_section_of_tsupport
      isOpen_ellipsoidOpenU₀ hρ₀_sub (F.isLocalFrameOn_b.contMDiffOn j.castSucc)
  let u : Π w : EllipsoidAmbient, TangentSpace 𝓘(ℝ, EllipsoidAmbient) w := φ • σ
  have hu_cmd : ContMDiff 𝓘(ℝ, EllipsoidAmbient) 𝓘(ℝ, EllipsoidAmbient).tangent ∞ (T% u) :=
    hφ_cd.contMDiff.smul_section hσ_cmd
  have hu_eq : ∀ w ∈ ellipsoidOpenU₀, u w = φ w • F.b j.castSucc w := fun w _ ↦ by
    by_cases hw : w ∈ tsupport (ρ₁ : EllipsoidAmbient → ℝ)
    · have hρ₀_1 : ρ₀ w = 1 := (hρ₁_sub hw).2.2.1
      simp [u, σ, φ, hρ₀_1]
    · have h0 : ρ₁ w = 0 := image_eq_zero_of_notMem_tsupport hw
      simp [u, σ, φ, h0]
  have hφ_ev : (φ ∘ ellipsoidSphericalMap a) =ᶠ[𝓝 y] U := by
    have hpre : ∀ᶠ w in 𝓝 y, ellipsoidSphericalMap a w ∈
        {q : EllipsoidAmbient | ρ₁ q = 1} ∩
          {q : EllipsoidAmbient | ellipsoidSphericalMap a (ψ_inv q) = q} := by
      have h1 : ∀ᶠ q in 𝓝 x, ρ₁ q = 1 := ρ₁.eventuallyEq_one
      have htend : Tendsto (ellipsoidSphericalMap a) (𝓝 y) (𝓝 x) :=
        hx_eq ▸ hψ_cd.continuousAt.tendsto
      exact htend.eventually (Filter.inter_mem h1 hright)
    have hleft := (hψ_cd.hasStrictFDerivAt hψ_fderiv (by simp)).eventually_left_inverse
    filter_upwards [hpre, hleft] with w ⟨hρ1, _⟩ hinv
    change ρ₁ (ellipsoidSphericalMap a w) * U (ψ_inv (ellipsoidSphericalMap a w)) = U w
    rw [hρ1, one_mul]
    have hinv' : ψ_inv (ellipsoidSphericalMap a w) = w := hinv
    rw [hinv']
  have hUy0 : U y = 0 := by simp [U, y]
  have hdU : fderiv ℝ U y = 0 := by
    let p0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0
    let p1 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1
    let p2 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2
    have hd0 : HasFDerivAt (fun w : Fin 3 → ℝ ↦ w 0 - z 0) p0 y :=
      (p0.hasFDerivAt.sub (hasFDerivAt_const (z 0) y)).congr_fderiv (sub_zero p0)
    have hd1 : HasFDerivAt (fun w : Fin 3 → ℝ ↦ w 1 - z 1) p1 y :=
      (p1.hasFDerivAt.sub (hasFDerivAt_const (z 1) y)).congr_fderiv (sub_zero p1)
    have hd2 : HasFDerivAt (fun w : Fin 3 → ℝ ↦ w 2 - 1) p2 y :=
      (p2.hasFDerivAt.sub (hasFDerivAt_const (1 : ℝ) y)).congr_fderiv (sub_zero p2)
    have hfull : HasFDerivAt U (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) y := by
      have h00 := ((hd0.pow 2).const_mul ((1 / 2 : ℝ) * c₁₁))
      have h11 := ((hd1.pow 2).const_mul ((1 / 2 : ℝ) * c₂₂))
      have h12 := ((hd1.const_mul c₂₃).mul hd2)
      have h22 := ((hd2.pow 2).const_mul ((1 / 2 : ℝ) * c₃₃))
      refine (((h00.add h11).add h12).add h22).congr_fderiv ?_
      ext v; simp [y]
    exact hfull.fderiv
  have hφx0 : φ x = 0 := by
    have h0 := hφ_ev.self_of_nhds
    change φ (ellipsoidSphericalMap a y) = U y at h0
    rw [← hx_eq] at h0
    exact h0.trans hUy0
  have hdφx : fderiv ℝ φ x = 0 := by
    have hcomp : fderiv ℝ (φ ∘ ellipsoidSphericalMap a) y = 0 := by
      rw [hφ_ev.fderiv_eq, hdU]
    have hc := fderiv_comp y (hφ_cd.contDiffAt.differentiableAt (by simp))
      (hψ_cd.differentiableAt (by simp))
    rw [← hx_eq] at hc
    rw [hc] at hcomp
    ext v
    have hy2 : 0 < y 2 := one_pos
    have hy1 : 0 < Real.sin (y 1) := hz
    obtain ⟨w, hw⟩ := (ellipsoidSphericalMapCLE ha hy2 hy1).surjective v
    have h1 := DFunLike.congr_fun hcomp w
    rw [ContinuousLinearMap.comp_apply, zero_apply,
      ← ellipsoidSphericalMapCLE_coe ha hy2 hy1] at h1
    exact hw ▸ h1
  have hgrad0 : TauCeti.Manifold.mgradient 𝓘(ℝ, EllipsoidAmbient) φ x = 0 := by
    rw [TauCeti.Manifold.mgradient_eq_zero_iff]
    ext v
    rw [mvfderiv_ambient_eq_fderiv, hdφx]
    simp
  have hboch : bochnerLaplacian 𝓘(ℝ, EllipsoidAmbient) u x =
      TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, EllipsoidAmbient) φ x • F.b j.castSucc x := by
    have hrough :=
      (leviCivitaConnection 𝓘(ℝ, EllipsoidAmbient) EllipsoidAmbient).roughLaplacian_smul
        hφ_cd.contMDiff hσ_cmd x
    have hσx : σ x = F.b j.castSucc x := by simp [σ]
    rw [bochnerLaplacian_def]
    change -(leviCivitaConnection 𝓘(ℝ, EllipsoidAmbient) EllipsoidAmbient).roughLaplacian
      (leviCivitaConnection 𝓘(ℝ, EllipsoidAmbient) EllipsoidAmbient) (φ • σ) x = _
    rw [hrough, hφx0, hgrad0, hσx]
    simp
  have hlap : TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, EllipsoidAmbient) φ x =
      ∑ k : Fin 3, hessian 𝓘(ℝ, EllipsoidAmbient) φ x (F.b k x) (F.b k x) := by
    let b : OrthonormalBasis (Fin 3) ℝ (TangentSpace 𝓘(ℝ, EllipsoidAmbient) x) :=
      (F.isLocalFrameOn_b.toBasisAt hxU).toOrthonormalBasis (by
        rw [orthonormal_iff_ite]; intro i k; simpa using F.b_inner hxU i k)
    rw [TauCeti.Manifold.laplaceBeltrami_eq_sum_hessian 𝓘(ℝ, EllipsoidAmbient) φ x b]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [b]
  have hinner : inner ℝ (F.b j.castSucc x) (bochnerLaplacian 𝓘(ℝ, EllipsoidAmbient) u x) =
      ∑ k : Fin 3, hessian 𝓘(ℝ, EllipsoidAmbient) φ x (F.b k x) (F.b k x) := by
    have hjj : inner ℝ (F.b j.castSucc x) (F.b j.castSucc x) = 1 := by
      simpa using F.b_inner hxU j.castSucc j.castSucc
    rw [hboch, real_inner_smul_right, hjj, mul_one, hlap]
  have hhess_ev (i k : Fin 3) :
      fderiv ℝ (fun w ↦ fderiv ℝ (φ ∘ ellipsoidSphericalMap a) w (Pi.single k 1)) y
          (Pi.single i 1) =
        fderiv ℝ (fun w ↦ fderiv ℝ U w (Pi.single k 1)) y (Pi.single i 1) := by
    have h1 : (fun w ↦ fderiv ℝ (φ ∘ ellipsoidSphericalMap a) w (Pi.single k 1)) =ᶠ[𝓝 y]
        fun w ↦ fderiv ℝ U w (Pi.single k 1) := by
      filter_upwards [eventually_eventually_nhds.mpr hφ_ev] with w hw
      rw [Filter.EventuallyEq.fderiv_eq hw]
    rw [h1.fderiv_eq]
  have hU_sec :
      let e0 : Fin 3 → ℝ := Pi.single 0 1
      let e1 : Fin 3 → ℝ := Pi.single 1 1
      let e2 : Fin 3 → ℝ := Pi.single 2 1
      fderiv ℝ (fun w ↦ fderiv ℝ U w e0) y e0 = c₁₁ ∧
        fderiv ℝ (fun w ↦ fderiv ℝ U w e1) y e1 = c₂₂ ∧
        fderiv ℝ (fun w ↦ fderiv ℝ U w e2) y e1 = c₂₃ ∧
        fderiv ℝ (fun w ↦ fderiv ℝ U w e2) y e2 = c₃₃ := by
    dsimp only
    let p0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0
    let p1 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1
    let p2 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2
    have hderiv_U (w : Fin 3 → ℝ) : HasFDerivAt U
        ((c₁₁ * (w 0 - z 0)) • p0 +
          (c₂₂ * (w 1 - z 1) + c₂₃ * (w 2 - 1)) • p1 +
          (c₂₃ * (w 1 - z 1) + c₃₃ * (w 2 - 1)) • p2) w := by
      have hd0 : HasFDerivAt (fun q : Fin 3 → ℝ ↦ q 0 - z 0) p0 w :=
        (p0.hasFDerivAt.sub (hasFDerivAt_const (z 0) w)).congr_fderiv (sub_zero p0)
      have hd1 : HasFDerivAt (fun q : Fin 3 → ℝ ↦ q 1 - z 1) p1 w :=
        (p1.hasFDerivAt.sub (hasFDerivAt_const (z 1) w)).congr_fderiv (sub_zero p1)
      have hd2 : HasFDerivAt (fun q : Fin 3 → ℝ ↦ q 2 - 1) p2 w :=
        (p2.hasFDerivAt.sub (hasFDerivAt_const (1 : ℝ) w)).congr_fderiv (sub_zero p2)
      refine ((((hd0.pow 2).const_mul ((1 / 2 : ℝ) * c₁₁)).add
        ((hd1.pow 2).const_mul ((1 / 2 : ℝ) * c₂₂))).add
        ((hd1.const_mul c₂₃).mul hd2)).add
        ((hd2.pow 2).const_mul ((1 / 2 : ℝ) * c₃₃)) |>.congr_fderiv ?_
      ext v; simp [p0, p1, p2]; ring
    have hf0 : (fun w ↦ fderiv ℝ U w (Pi.single 0 1)) = fun w ↦ c₁₁ * (w 0 - z 0) := by
      funext w; rw [(hderiv_U w).fderiv]; simp [p0, p1, p2]
    have hf1 : (fun w ↦ fderiv ℝ U w (Pi.single 1 1)) =
        fun w ↦ c₂₂ * (w 1 - z 1) + c₂₃ * (w 2 - 1) := by
      funext w; rw [(hderiv_U w).fderiv]; simp [p0, p1, p2]
    have hf2 : (fun w ↦ fderiv ℝ U w (Pi.single 2 1)) =
        fun w ↦ c₂₃ * (w 1 - z 1) + c₃₃ * (w 2 - 1) := by
      funext w; rw [(hderiv_U w).fderiv]; simp [p0, p1, p2]
    have hd2_lin : HasFDerivAt (fun w : Fin 3 → ℝ ↦ c₂₃ * (w 1 - z 1) + c₃₃ * (w 2 - 1))
        (c₂₃ • p1 + c₃₃ • p2) y :=
      (((p1.hasFDerivAt.sub (hasFDerivAt_const (z 1) y)).const_mul c₂₃).add
        ((p2.hasFDerivAt.sub (hasFDerivAt_const (1 : ℝ) y)).const_mul c₃₃)).congr_fderiv
        (by ext v; simp [p1, p2])
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hf0]
      have hd : HasFDerivAt (fun w : Fin 3 → ℝ ↦ c₁₁ * (w 0 - z 0)) (c₁₁ • p0) y :=
        ((p0.hasFDerivAt.sub (hasFDerivAt_const (z 0) y)).const_mul c₁₁).congr_fderiv
          (by ext v; simp [p0])
      rw [hd.fderiv]; simp [p0]
    · rw [hf1]
      have hd : HasFDerivAt (fun w : Fin 3 → ℝ ↦ c₂₂ * (w 1 - z 1) + c₂₃ * (w 2 - 1))
          (c₂₂ • p1 + c₂₃ • p2) y :=
        (((p1.hasFDerivAt.sub (hasFDerivAt_const (z 1) y)).const_mul c₂₂).add
          ((p2.hasFDerivAt.sub (hasFDerivAt_const (1 : ℝ) y)).const_mul c₂₃)).congr_fderiv
          (by ext v; simp [p1, p2])
      rw [hd.fderiv]; simp [p1, p2]
    · rw [hf2, hd2_lin.fderiv]; simp [p1, p2]
    · rw [hf2, hd2_lin.fderiv]; simp [p1, p2]
  have hsym := ellipsoid_hessian_sum_eq_principalSymbol ha (z 0) (z 1) hz (hφ_cd.of_le (by simp))
    (by rwa [← hx_eq])
  dsimp only at hsym
  rw [← hx_eq] at hsym
  rw [hhess_ev 0 0, hhess_ev 1 1, hhess_ev 1 2, hhess_ev 2 2,
    hU_sec.1, hU_sec.2.1, hU_sec.2.2.1, hU_sec.2.2.2] at hsym
  exact ⟨φ, u, hφ_cd, hu_cmd, hu_eq, hφx0, hdφx, hinner.trans hsym⟩

end PrincipalSymbol

end Papers.arxiv_2405_11562
