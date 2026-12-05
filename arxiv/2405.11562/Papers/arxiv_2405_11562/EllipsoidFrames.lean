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

public import PaperLib.Geometry.Riemannian.EllipsoidGeometry
public import Papers.arxiv_2405_11562.DiffusionOperators.Operators
public import Papers.arxiv_2405_11562.EllipsoidFrames.Setup
public import Papers.arxiv_2405_11562.SecondFundamentalForm

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Papers.arxiv_2405_11562.DiffusionOperators.Identities
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Immersion
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Biaxial Ellipsoid Connection Forms, Curvatures, and Frame Coefficients

Formalization (in Lean under standard Lean axioms) of the biaxial ellipsoid moving-frame
connection `1`-forms, Gaussian and mean curvatures, and adapted-frame coefficients (`\label{esim}`,
`\label{kehys}`, `laplace.tex`, lines 281–309) from Jukka Tuomela, *"On the restriction of various
Laplace operators on submanifolds"* (`arXiv:2405.11562v1`), re-exporting the frame setup from
`Papers.arxiv_2405_11562.EllipsoidFrames.Setup`:

1. **Biaxial ellipsoid setup (`Setup.lean`)**: `ellipsoidSphericalMap`, `ellipsoidLambda`,
   `ellipsoidHatLambda`, `ellipsoidOpenU₀`, `ellipsoidOpenU`, `ellipsoidFrameB`,
   `fderiv_ellipsoidSphericalMap_kehys`, `ellipsoidAdaptedFrame`, and `ellipsoidSphericalChart`.
2. **Curvatures, connection `1`-forms, and frame coefficients**:
   `κ = 1 / λ⁴`, `2 H = -1 / (a λ) - a / λ³`, `t₁₁ = -1 / (a λ)`, `t₂₂ = -a / λ³`,
   `t₁₂ = t₂₁ = 0`, `ω₁₂`, `ω₁₃`, `ω₂₃`, `γ₁ = cos y₂ / (λ sin y₂)`, `γ₂ = γ₃ = 0`, `α₁ = 0`, and
   `α₂ = (1 - a²) sin(2 y₂) / (2 λ³)`.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Metric Module Set TauCeti
  TauCeti.Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace TauCeti Topology

noncomputable section

namespace Papers.arxiv_2405_11562

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### 1. Curvatures, Connection `1`-Forms, and Frame Coefficients -/

private def ellipsoidCoordCLM (k : Fin 3) : EllipsoidAmbient →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj k).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap

@[simp] private lemma ellipsoidCoordCLM_apply (k : Fin 3) (x : EllipsoidAmbient) :
    ellipsoidCoordCLM k x = x k := (rfl)

private def ellipsoidRotXY : EllipsoidAmbient →L[ℝ] EllipsoidAmbient :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![-ellipsoidCoordCLM 1, ellipsoidCoordCLM 0, 0])

@[simp] private lemma ellipsoidRotXY_apply_zero (x : EllipsoidAmbient) :
    ellipsoidRotXY x 0 = -x 1 := (rfl)

@[simp] private lemma ellipsoidRotXY_apply_one (x : EllipsoidAmbient) :
    ellipsoidRotXY x 1 = x 0 := (rfl)

@[simp] private lemma ellipsoidRotXY_apply_two (x : EllipsoidAmbient) :
    ellipsoidRotXY x 2 = 0 := (rfl)

private lemma hasFDerivAt_inv_sqrt_smul {q : EllipsoidAmbient → ℝ}
    {dq : EllipsoidAmbient →L[ℝ] ℝ} {x : EllipsoidAmbient} (hq : HasFDerivAt q dq x)
    (hq_pos : 0 < q x) (L : EllipsoidAmbient →L[ℝ] EllipsoidAmbient) :
    HasFDerivAt (fun z ↦ (Real.sqrt (q z))⁻¹ • L z)
      ((Real.sqrt (q x))⁻¹ • L -
        ((2 * Real.sqrt (q x) ^ 3)⁻¹ • dq).smulRight (L x)) x := by
  have hs_ne : Real.sqrt (q x) ≠ 0 := (Real.sqrt_pos_of_pos hq_pos).ne'
  have hsqrt : HasFDerivAt (fun z ↦ Real.sqrt (q z)) ((1 / (2 * Real.sqrt (q x))) • dq) x :=
    (Real.hasDerivAt_sqrt hq_pos.ne').comp_hasFDerivAt x hq
  have hinv : HasFDerivAt (fun z ↦ (Real.sqrt (q z))⁻¹)
      ((-(Real.sqrt (q x) ^ 2)⁻¹) • ((1 / (2 * Real.sqrt (q x))) • dq)) x :=
    (hasDerivAt_inv hs_ne).comp_hasFDerivAt x hsqrt
  refine (hinv.smul L.hasFDerivAt).congr_fderiv ?_
  ext v k
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hs_ne]; ring

private lemma fderiv_ellipsoidFrameB_zero (a : ℝ) {x : EllipsoidAmbient}
    (hx : x ∈ ellipsoidOpenU₀) (v : EllipsoidAmbient) :
    fderiv ℝ (fun z ↦ ellipsoidFrameB a z 0) x v =
      (Real.sqrt (x 0 ^ 2 + x 1 ^ 2))⁻¹ • ellipsoidRotXY v -
        ((x 0 * v 0 + x 1 * v 1) / Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ^ 3) • ellipsoidRotXY x := by
  rw [mem_ellipsoidOpenU₀_iff] at hx
  let p0 := ellipsoidCoordCLM 0
  let p1 := ellipsoidCoordCLM 1
  have hq : HasFDerivAt (fun z : EllipsoidAmbient ↦ z 0 ^ 2 + z 1 ^ 2)
      ((2 * x 0) • p0 + (2 * x 1) • p1) x :=
    ((p0.hasFDerivAt.pow 2).add (p1.hasFDerivAt.pow 2)).congr_fderiv
      (by ext w; simp [p0, p1])
  have heq : (fun z : EllipsoidAmbient ↦ ellipsoidFrameB a z 0) =
      fun z ↦ (Real.sqrt (z 0 ^ 2 + z 1 ^ 2))⁻¹ • ellipsoidRotXY z := by
    funext z; ext k; fin_cases k <;>
      simp [ellipsoidFrameB_zero, div_eq_inv_mul]
  rw [heq, (hasFDerivAt_inv_sqrt_smul hq hx ellipsoidRotXY).fderiv]
  ext k; dsimp only [p0, p1]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply, add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, ellipsoidCoordCLM_apply]; ring

private lemma fderiv_ellipsoidFrameB_two (a : ℝ) {x : EllipsoidAmbient}
    (hx : x ∈ ellipsoidOpenU₀) (v : EllipsoidAmbient) :
    fderiv ℝ (fun z ↦ ellipsoidFrameB a z 2) x v =
      (Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + a ^ 4 * x 2 ^ 2))⁻¹ • ellipsoidScale 1 1 (a ^ 2) v -
        ((x 0 * v 0 + x 1 * v 1 + a ^ 4 * x 2 * v 2) /
          Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + a ^ 4 * x 2 ^ 2) ^ 3) •
          ellipsoidScale 1 1 (a ^ 2) x := by
  rw [mem_ellipsoidOpenU₀_iff] at hx
  have hN_pos : 0 < x 0 ^ 2 + x 1 ^ 2 + a ^ 4 * x 2 ^ 2 :=
    add_pos_of_pos_of_nonneg hx (by positivity)
  let p0 := ellipsoidCoordCLM 0
  let p1 := ellipsoidCoordCLM 1
  let p2 := ellipsoidCoordCLM 2
  have hq : HasFDerivAt (fun z : EllipsoidAmbient ↦ z 0 ^ 2 + z 1 ^ 2 + a ^ 4 * z 2 ^ 2)
      ((2 * x 0) • p0 + (2 * x 1) • p1 + (2 * a ^ 4 * x 2) • p2) x :=
    (((p0.hasFDerivAt.pow 2).add (p1.hasFDerivAt.pow 2)).add
      ((p2.hasFDerivAt.pow 2).const_mul (a ^ 4))).congr_fderiv
      (by ext w; simp [p0, p1, p2]; ring)
  have heq : (fun z : EllipsoidAmbient ↦ ellipsoidFrameB a z 2) =
      fun z ↦ (Real.sqrt (z 0 ^ 2 + z 1 ^ 2 + a ^ 4 * z 2 ^ 2))⁻¹ •
        ellipsoidScale 1 1 (a ^ 2) z := by
    funext z; ext k; fin_cases k <;> simp [ellipsoidFrameB_two, div_eq_inv_mul]
  rw [heq, (hasFDerivAt_inv_sqrt_smul hq hN_pos (ellipsoidScale 1 1 (a ^ 2))).fderiv]
  ext k; dsimp only [p0, p1, p2]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply, add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, ellipsoidCoordCLM_apply]; ring

private lemma ellipsoid_omega_eq_inner_fderiv {a : ℝ} (ha : 0 < a) {x : EllipsoidAmbient}
    (hx : x ∈ ellipsoidOpenU₀) (i j : Fin 3) (v : TangentSpace 𝓘(ℝ, EllipsoidAmbient) x) :
    (ellipsoidAdaptedFrame ha).omega i j x ![v] =
      inner ℝ (ellipsoidFrameB a x i)
        (fderiv ℝ (fun z ↦ ellipsoidFrameB a z j) x (NormedSpace.fromTangentSpace x v)) := by
  rw [(ellipsoidAdaptedFrame ha).omega_apply hx i j ![v], Matrix.cons_val_zero,
    TauCeti.Manifold.inner_tangentSpace_vectorSpace, ellipsoidAdaptedFrame_b_fromTangentSpace,
    leviCivitaConnection_ellipsoidAdaptedFrame_b ha hx j v]

/-- Ambient connection `1`-form `ω_{01}` (`ω_{12}` in `1`-based indexing) on `ellipsoidOpenU₀`. -/
theorem ellipsoid_omega_zero_one {a : ℝ} (ha : 0 < a) {x : EllipsoidAmbient}
    (hx : x ∈ ellipsoidOpenU₀) :
    let r := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
    let N := Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + a ^ 4 * x 2 ^ 2)
    (ellipsoidAdaptedFrame ha).omega 0 1 x =
      (a ^ 2 * x 2 / (r * N)) • (ellipsoidAdaptedFrame ha).theta 0 x := by
  intro r N
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  have hv : v = ![v 0] := by ext k; fin_cases k; rfl
  rw [hv, (ellipsoidAdaptedFrame ha).omega_skew hx 0 1, ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.smul_apply, AdaptedOrthonormalFrameOn.theta_apply,
    Matrix.cons_val_zero, ellipsoid_omega_eq_inner_fderiv ha hx 1 0 (v 0),
    fderiv_ellipsoidFrameB_zero a hx, TauCeti.Manifold.inner_tangentSpace_vectorSpace,
    ellipsoidAdaptedFrame_b_fromTangentSpace]
  set w : EllipsoidAmbient := NormedSpace.fromTangentSpace x (v 0)
  rw [mem_ellipsoidOpenU₀_iff] at hx
  have hN2 : 0 < x 0 ^ 2 + x 1 ^ 2 + a ^ 4 * x 2 ^ 2 := add_pos_of_pos_of_nonneg hx (by positivity)
  have hr_ne : r ≠ 0 := (Real.sqrt_pos_of_pos hx).ne'
  have hN_ne : N ≠ 0 := (Real.sqrt_pos_of_pos hN2).ne'
  have hr_sq : r ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt hx.le
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
    ellipsoidFrameB_zero, ellipsoidFrameB_one, ellipsoidRotXY_apply_zero, ellipsoidRotXY_apply_one,
    ellipsoidRotXY_apply_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  change -(_ : ℝ) = _
  dsimp only [r, N] at hr_ne hN_ne hr_sq ⊢
  field_simp [hr_ne, hN_ne]; rw [hr_sq]; ring

/-- Ambient connection `1`-form `ω_{02}` (`ω_{13}` in `1`-based indexing) on `ellipsoidOpenU₀`. -/
theorem ellipsoid_omega_zero_two {a : ℝ} (ha : 0 < a) {x : EllipsoidAmbient}
    (hx : x ∈ ellipsoidOpenU₀) :
    let N := Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + a ^ 4 * x 2 ^ 2)
    (ellipsoidAdaptedFrame ha).omega 0 2 x =
      (1 / N) • (ellipsoidAdaptedFrame ha).theta 0 x := by
  intro N
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  have hv : v = ![v 0] := by ext k; fin_cases k; rfl
  rw [hv, ContinuousAlternatingMap.smul_apply, AdaptedOrthonormalFrameOn.theta_apply,
    Matrix.cons_val_zero, ellipsoid_omega_eq_inner_fderiv ha hx 0 2 (v 0),
    fderiv_ellipsoidFrameB_two a hx, TauCeti.Manifold.inner_tangentSpace_vectorSpace,
    ellipsoidAdaptedFrame_b_fromTangentSpace]
  set w : EllipsoidAmbient := NormedSpace.fromTangentSpace x (v 0)
  rw [mem_ellipsoidOpenU₀_iff] at hx
  have hN2 : 0 < x 0 ^ 2 + x 1 ^ 2 + a ^ 4 * x 2 ^ 2 := add_pos_of_pos_of_nonneg hx (by positivity)
  have hr_ne : Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ≠ 0 := (Real.sqrt_pos_of_pos hx).ne'
  have hN_ne : N ≠ 0 := (Real.sqrt_pos_of_pos hN2).ne'
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
    ellipsoidFrameB_zero, ellipsoidScale_apply, ellipsoidWeight_zero, ellipsoidWeight_one,
    ellipsoidWeight_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  dsimp only [N] at hN_ne ⊢
  field_simp [hr_ne, hN_ne]; ring

/-- Ambient connection `1`-form `ω_{12}` (`ω_{23}` in `1`-based indexing) on `ellipsoidOpenU₀`. -/
theorem ellipsoid_omega_one_two {a : ℝ} (ha : 0 < a) {x : EllipsoidAmbient}
    (hx : x ∈ ellipsoidOpenU₀) :
    let r := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
    let N := Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + a ^ 4 * x 2 ^ 2)
    (ellipsoidAdaptedFrame ha).omega 1 2 x =
      (a ^ 2 * (r ^ 2 + a ^ 2 * x 2 ^ 2) / N ^ 3) • (ellipsoidAdaptedFrame ha).theta 1 x +
        (a ^ 2 * (1 - a ^ 2) * r * x 2 / N ^ 3) • (ellipsoidAdaptedFrame ha).theta 2 x := by
  intro r N
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  have hv : v = ![v 0] := by ext k; fin_cases k; rfl
  rw [hv, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.smul_apply, AdaptedOrthonormalFrameOn.theta_apply,
    AdaptedOrthonormalFrameOn.theta_apply, Matrix.cons_val_zero,
    ellipsoid_omega_eq_inner_fderiv ha hx 1 2 (v 0), fderiv_ellipsoidFrameB_two a hx,
    TauCeti.Manifold.inner_tangentSpace_vectorSpace,
    TauCeti.Manifold.inner_tangentSpace_vectorSpace, ellipsoidAdaptedFrame_b_fromTangentSpace,
    ellipsoidAdaptedFrame_b_fromTangentSpace]
  set w : EllipsoidAmbient := NormedSpace.fromTangentSpace x (v 0)
  rw [mem_ellipsoidOpenU₀_iff] at hx
  have hN2 : 0 < x 0 ^ 2 + x 1 ^ 2 + a ^ 4 * x 2 ^ 2 := add_pos_of_pos_of_nonneg hx (by positivity)
  have hr_ne : r ≠ 0 := (Real.sqrt_pos_of_pos hx).ne'
  have hN_ne : N ≠ 0 := (Real.sqrt_pos_of_pos hN2).ne'
  have hr_sq : r ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt hx.le
  have hN_sq : N ^ 2 = x 0 ^ 2 + x 1 ^ 2 + a ^ 4 * x 2 ^ 2 := Real.sq_sqrt hN2.le
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
    ellipsoidFrameB_one, ellipsoidFrameB_two, ellipsoidScale_apply, ellipsoidWeight_zero,
    ellipsoidWeight_one, ellipsoidWeight_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul]
  dsimp only [r, N] at hr_ne hN_ne hr_sq hN_sq ⊢
  field_simp [hr_ne, hN_ne]; simp only [hr_sq, hN_sq]; ring

/-- Connection `1`-forms `ω_{12}`, `ω_{13}`, `ω_{23}` at `ψ(y)` (`laplace.tex`, lines 302–308). -/
theorem ellipsoid_connectionForms_spherical {a : ℝ} (ha : 0 < a) {y : Fin 3 → ℝ}
    (hy₃ : 0 < y 2) (hy₂ : 0 < Real.sin (y 1)) :
    let F := ellipsoidAdaptedFrame ha
    let x := ellipsoidSphericalMap a y
    let lam := ellipsoidLambda a (y 1)
    F.omega 0 1 x = (Real.cos (y 1) / (y 2 * lam * Real.sin (y 1))) • F.theta 0 x ∧
      F.omega 0 2 x = (1 / (a * y 2 * lam)) • F.theta 0 x ∧
      F.omega 1 2 x = (a / (y 2 * lam ^ 3)) • F.theta 1 x +
        ((1 - a ^ 2) * Real.sin (2 * y 1) / (2 * y 2 * lam ^ 3)) • F.theta 2 x := by
  intro F x lam
  have hx : x ∈ ellipsoidOpenU₀ := ellipsoidSphericalMap_mem_openU₀ ha hy₃ hy₂
  have hlam_pos : 0 < lam := ellipsoidLambda_pos ha (y 1)
  have hr_eq : Real.sqrt (x 0 ^ 2 + x 1 ^ 2) = a * y 2 * Real.sin (y 1) := by
    have h1 : x 0 ^ 2 + x 1 ^ 2 = (a * y 2 * Real.sin (y 1)) ^ 2 := by
      simp only [x, ellipsoidSphericalMap_apply_zero, ellipsoidSphericalMap_apply_one]
      linear_combination (a * y 2 * Real.sin (y 1)) ^ 2 * Real.cos_sq_add_sin_sq (y 0)
    rw [h1, Real.sqrt_sq (by positivity)]
  have hN_eq : Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + a ^ 4 * x 2 ^ 2) = a * y 2 * lam := by
    have h2 : x 0 ^ 2 + x 1 ^ 2 + a ^ 4 * x 2 ^ 2 = (a * y 2 * lam) ^ 2 := by
      have hlam_sq : lam ^ 2 = a ^ 2 * Real.cos (y 1) ^ 2 + Real.sin (y 1) ^ 2 :=
        ellipsoidLambda_sq a (y 1)
      simp only [x, ellipsoidSphericalMap_apply_zero, ellipsoidSphericalMap_apply_one,
        ellipsoidSphericalMap_apply_two]
      linear_combination (a * y 2 * Real.sin (y 1)) ^ 2 * Real.cos_sq_add_sin_sq (y 0) -
        (a * y 2) ^ 2 * hlam_sq
    rw [h2, Real.sqrt_sq (by positivity)]
  have ha_ne : a ≠ 0 := ha.ne'
  have hy₃_ne : y 2 ≠ 0 := hy₃.ne'
  have hy₂_ne : Real.sin (y 1) ≠ 0 := hy₂.ne'
  have hlam_ne : lam ≠ 0 := hlam_pos.ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [ellipsoid_omega_zero_one ha hx]; dsimp only; rw [hr_eq, hN_eq]
    refine congrArg (· • F.theta 0 x) ?_
    simp only [x, ellipsoidSphericalMap_apply_two]; field_simp [ha_ne, hy₃_ne, hy₂_ne, hlam_ne]
  · rw [ellipsoid_omega_zero_two ha hx]; dsimp only; rw [hN_eq]
  · rw [ellipsoid_omega_one_two ha hx]; dsimp only; rw [hr_eq, hN_eq]
    refine congrArg₂ (· + ·) (congrArg (· • F.theta 1 x) ?_) (congrArg (· • F.theta 2 x) ?_)
    · simp only [x, ellipsoidSphericalMap_apply_two]; field_simp [ha_ne, hy₃_ne, hlam_ne]
      linear_combination Real.cos_sq_add_sin_sq (y 1)
    · simp only [x, ellipsoidSphericalMap_apply_two, Real.sin_two_mul]
      field_simp [ha_ne, hy₃_ne, hlam_ne]

/-- **Gaussian curvature `κ = 1 / λ⁴`** on `Ellipsoid ha ha one_pos` (`laplace.tex`, line 296),
matching `gaussianCurvature_ellipsoid`. -/
theorem gaussianCurvature_ellipsoidSphericalChart {a : ℝ} (ha : 0 < a)
    (z : EuclideanSpace ℝ (Fin 2)) :
    gaussianCurvature (𝓡 2) (Ellipsoid ha ha one_pos) (ellipsoidSphericalChart ha z) =
      1 / ellipsoidLambda a (z 1) ^ 4 := by
  rw [gaussianCurvature_ellipsoid ha ha one_pos, ellipsoidCoe_sphericalChart]
  have ha_ne : a ≠ 0 := ha.ne'
  have hlam_sq : ellipsoidLambda a (z 1) ^ 2 = a ^ 2 * Real.cos (z 1) ^ 2 + Real.sin (z 1) ^ 2 :=
    ellipsoidLambda_sq a (z 1)
  have hquad : a ^ 2 * a ^ 2 * 1 ^ 2 *
      (ellipsoidSphericalMap a ![z 0, z 1, 1] 0 ^ 2 / a ^ 4 +
        ellipsoidSphericalMap a ![z 0, z 1, 1] 1 ^ 2 / a ^ 4 +
        ellipsoidSphericalMap a ![z 0, z 1, 1] 2 ^ 2 / 1 ^ 4) ^ 2 =
      ellipsoidLambda a (z 1) ^ 4 := by
    simp only [ellipsoidSphericalMap_apply_zero, ellipsoidSphericalMap_apply_one,
      ellipsoidSphericalMap_apply_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    have hsum : (a * 1 * Real.cos (z 0) * Real.sin (z 1)) ^ 2 / a ^ 4 +
        (a * 1 * Real.sin (z 0) * Real.sin (z 1)) ^ 2 / a ^ 4 +
        (1 * Real.cos (z 1)) ^ 2 / 1 ^ 4 = ellipsoidLambda a (z 1) ^ 2 / a ^ 2 := by
      field_simp [ha_ne]
      linear_combination Real.sin (z 1) ^ 2 * Real.cos_sq_add_sin_sq (z 0) - hlam_sq
    rw [hsum]; field_simp [ha_ne]
  rw [hquad]

/-- **Frame coefficients `t_{ij}`, `γ_j`, `α_j`, and mean curvature `2 H`** along `M` (`y₃ = 1`,
`laplace.tex`, lines 296–308). -/
theorem ellipsoid_frameCoeffs_sphericalChart {a : ℝ} (ha : 0 < a) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : 0 < Real.sin (z 1)) :
    let F := ellipsoidAdaptedFrame ha
    let p := ellipsoidSphericalChart ha z
    let x := ellipsoidCoe (hA := ha) (hB := ha) (hC := one_pos) p
    let lam := ellipsoidLambda a (z 1)
    F.t₁₁ x = -1 / (a * lam) ∧
      F.t₂₂ x = -a / lam ^ 3 ∧
      F.t₁₂ x = 0 ∧
      F.t₂₁ x = 0 ∧
      2 * F.meanCurvature p = -1 / (a * lam) - a / lam ^ 3 ∧
      F.extrinsicGaussianCurvature p = 1 / lam ^ 4 ∧
      F.gamma 0 x = Real.cos (z 1) / (lam * Real.sin (z 1)) ∧
      F.gamma 1 x = 0 ∧
      F.gamma 2 x = 0 ∧
      F.alpha 0 x = 0 ∧
      F.alpha 1 x = (1 - a ^ 2) * Real.sin (2 * z 1) / (2 * lam ^ 3) := by
  intro F p x lam
  have hx_eq : x = ellipsoidSphericalMap a ![z 0, z 1, 1] := ellipsoidCoe_sphericalChart ha z
  have hx : x ∈ ellipsoidOpenU₀ := hx_eq ▸ ellipsoidSphericalMap_mem_openU₀ ha one_pos hz
  obtain ⟨hω01, hω02, hω12⟩ := ellipsoid_connectionForms_spherical ha
    (y := ![z 0, z 1, 1]) one_pos hz
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, one_mul] at hω01 hω02 hω12
  rw [← hx_eq] at hω01 hω02 hω12
  have ht11 : F.t₁₁ x = -1 / (a * lam) := by
    rw [AdaptedOrthonormalFrameOn.t₁₁_def, hω02, ContinuousAlternatingMap.smul_apply,
      F.theta_apply_b hx 0 0]; simp [lam, neg_div]
  have ht22 : F.t₂₂ x = -a / lam ^ 3 := by
    rw [AdaptedOrthonormalFrameOn.t₂₂_def, hω12, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
      F.theta_apply_b hx 1 1, F.theta_apply_b hx 2 1]; simp [lam, neg_div]
  have ht12 : F.t₁₂ x = 0 := by
    rw [AdaptedOrthonormalFrameOn.t₁₂_def, hω02, ContinuousAlternatingMap.smul_apply,
      F.theta_apply_b hx 0 1]; simp
  have ht21 : F.t₂₁ x = 0 := by
    rw [AdaptedOrthonormalFrameOn.t₂₁_def, hω12, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
      F.theta_apply_b hx 1 0, F.theta_apply_b hx 2 0]; simp
  refine ⟨ht11, ht22, ht12, ht21, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [AdaptedOrthonormalFrameOn.meanCurvature_def, ht11, ht22]; ring
  · rw [AdaptedOrthonormalFrameOn.extrinsicGaussianCurvature_def, ht11, ht22, ht12]
    have ha_ne : a ≠ 0 := ha.ne'
    have hlam_ne : lam ≠ 0 := (ellipsoidLambda_pos ha (z 1)).ne'
    field_simp [ha_ne, hlam_ne]; ring
  · rw [AdaptedOrthonormalFrameOn.gamma_def, hω01, ContinuousAlternatingMap.smul_apply,
      F.theta_apply_b hx 0 0]; simp [lam]
  · rw [AdaptedOrthonormalFrameOn.gamma_def, hω01, ContinuousAlternatingMap.smul_apply,
      F.theta_apply_b hx 0 1]; simp
  · rw [AdaptedOrthonormalFrameOn.gamma_def, hω01, ContinuousAlternatingMap.smul_apply,
      F.theta_apply_b hx 0 2]; simp
  · rw [AdaptedOrthonormalFrameOn.alpha_def, show (0 : Fin 2).castSucc = 0 from rfl, hω02,
      ContinuousAlternatingMap.smul_apply, F.theta_apply_b hx 0 2]; simp
  · rw [AdaptedOrthonormalFrameOn.alpha_def, show (1 : Fin 2).castSucc = 1 from rfl, hω12,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.smul_apply, F.theta_apply_b hx 1 2, F.theta_apply_b hx 2 2]
    simp [lam]

end Papers.arxiv_2405_11562
