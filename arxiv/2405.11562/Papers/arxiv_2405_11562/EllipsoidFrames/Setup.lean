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
public import Papers.arxiv_2405_11562.SecondFundamentalForm

import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace

/-!
# Biaxial Ellipsoid Coordinates, Moving Frame, and Surface Spherical Chart

Formalization (in Lean under standard Lean axioms) of the biaxial ellipsoid moving-frame setup
(`\label{esim}`, `\label{kehys}`) from Section 3 (lines 272–294) of Jukka Tuomela, *"On the
restriction of various Laplace operators on submanifolds"* (`arXiv:2405.11562`):

* `ellipsoidSphericalMap`, `ellipsoidLambda`, `ellipsoidHatLambda`, `ellipsoidOpenU₀`, and
  `ellipsoidOpenU`.
* `ellipsoidFrameB`, orthonormality (`orthonormal_ellipsoidFrameB`), and pushforward of the
  coordinate frame `ellipsoidCoordFrameKehys` (`fderiv_ellipsoidSphericalMap_kehys`).
* `ellipsoidAdaptedFrame` (`AdaptedOrthonormalFrameOn`) and surface spherical chart
  `ellipsoidSphericalChart` (`mfderiv_ellipsoidSphericalChart_kehys`).
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Metric Module Set TauCeti
  TauCeti.Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace TauCeti Topology

noncomputable section

namespace Papers.arxiv_2405_11562

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### 1. Biaxial Ellipsoid Coordinates and Adapted Orthonormal Frame -/

/-- Spherical-like ambient coordinate map `\psi(y)` from `\label{esim}`. -/
def ellipsoidSphericalMap (a : ℝ) (y : Fin 3 → ℝ) : EllipsoidAmbient :=
  !₂[a * y 2 * Real.cos (y 0) * Real.sin (y 1),
    a * y 2 * Real.sin (y 0) * Real.sin (y 1), y 2 * Real.cos (y 1)]

theorem ellipsoidSphericalMap_def (a : ℝ) (y : Fin 3 → ℝ) :
    ellipsoidSphericalMap a y = !₂[a * y 2 * Real.cos (y 0) * Real.sin (y 1),
      a * y 2 * Real.sin (y 0) * Real.sin (y 1), y 2 * Real.cos (y 1)] := (rfl)

@[simp] theorem ellipsoidSphericalMap_apply_zero (a : ℝ) (y : Fin 3 → ℝ) :
    ellipsoidSphericalMap a y 0 = a * y 2 * Real.cos (y 0) * Real.sin (y 1) := (rfl)

@[simp] theorem ellipsoidSphericalMap_apply_one (a : ℝ) (y : Fin 3 → ℝ) :
    ellipsoidSphericalMap a y 1 = a * y 2 * Real.sin (y 0) * Real.sin (y 1) := (rfl)

@[simp] theorem ellipsoidSphericalMap_apply_two (a : ℝ) (y : Fin 3 → ℝ) :
    ellipsoidSphericalMap a y 2 = y 2 * Real.cos (y 1) := (rfl)

/-- Smoothness of `ellipsoidSphericalMap a`. -/
theorem contDiff_ellipsoidSphericalMap (a : ℝ) : ContDiff ℝ ∞ (ellipsoidSphericalMap a) := by
  let p (j : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have hpi : ContDiff ℝ ∞ (fun y : Fin 3 → ℝ ↦ fun k : Fin 3 ↦ ellipsoidSphericalMap a y k) := by
    refine contDiff_pi.mpr fun k ↦ ?_
    fin_cases k
    · exact (((contDiff_const.mul (p 2).contDiff).mul
        (Real.contDiff_cos.comp (p 0).contDiff)).mul (Real.contDiff_sin.comp (p 1).contDiff))
    · exact (((contDiff_const.mul (p 2).contDiff).mul
        (Real.contDiff_sin.comp (p 0).contDiff)).mul (Real.contDiff_sin.comp (p 1).contDiff))
    · exact (p 2).contDiff.mul (Real.contDiff_cos.comp (p 1).contDiff)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp hpi

/-- Profile function `\lambda(y_2) = \sqrt{a^2 \cos^2 y_2 + \sin^2 y_2}`. -/
def ellipsoidLambda (a y₂ : ℝ) : ℝ :=
  Real.sqrt (a ^ 2 * Real.cos y₂ ^ 2 + Real.sin y₂ ^ 2)

/-- Dual profile function `\hat\lambda(y_2) = \sqrt{a^2 \sin^2 y_2 + \cos^2 y_2}`. -/
def ellipsoidHatLambda (a y₂ : ℝ) : ℝ :=
  Real.sqrt (a ^ 2 * Real.sin y₂ ^ 2 + Real.cos y₂ ^ 2)

@[simp] theorem ellipsoidLambda_sq (a y₂ : ℝ) :
    ellipsoidLambda a y₂ ^ 2 = a ^ 2 * Real.cos y₂ ^ 2 + Real.sin y₂ ^ 2 :=
  Real.sq_sqrt (by positivity)

@[simp] theorem ellipsoidHatLambda_sq (a y₂ : ℝ) :
    ellipsoidHatLambda a y₂ ^ 2 = a ^ 2 * Real.sin y₂ ^ 2 + Real.cos y₂ ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem ellipsoidLambda_pos {a : ℝ} (ha : 0 < a) (y₂ : ℝ) : 0 < ellipsoidLambda a y₂ := by
  refine Real.sqrt_pos_of_pos ?_
  have hmin : 0 < min (a ^ 2) 1 := lt_min (sq_pos_of_pos ha) one_pos
  nlinarith [Real.cos_sq_add_sin_sq y₂, min_le_left (a ^ 2) 1, min_le_right (a ^ 2) 1,
    sq_nonneg (Real.cos y₂), sq_nonneg (Real.sin y₂)]

theorem ellipsoidHatLambda_pos {a : ℝ} (ha : 0 < a) (y₂ : ℝ) : 0 < ellipsoidHatLambda a y₂ := by
  refine Real.sqrt_pos_of_pos ?_
  have hmin : 0 < min (a ^ 2) 1 := lt_min (sq_pos_of_pos ha) one_pos
  nlinarith [Real.cos_sq_add_sin_sq y₂, min_le_left (a ^ 2) 1, min_le_right (a ^ 2) 1,
    sq_nonneg (Real.cos y₂), sq_nonneg (Real.sin y₂)]

@[simp] theorem ellipsoidLambda_one (y₂ : ℝ) : ellipsoidLambda 1 y₂ = 1 := by
  rw [ellipsoidLambda, one_pow, one_mul, Real.cos_sq_add_sin_sq, Real.sqrt_one]

@[simp] theorem ellipsoidHatLambda_one (y₂ : ℝ) : ellipsoidHatLambda 1 y₂ = 1 := by
  rw [ellipsoidHatLambda, one_pow, one_mul, add_comm, Real.cos_sq_add_sin_sq, Real.sqrt_one]

/-- Ambient open domain `U₀ = {x ∈ ℝ³ | 0 < x₀² + x₁²}` complementary to the symmetry axis. -/
def ellipsoidOpenU₀ : Set EllipsoidAmbient := {x : EllipsoidAmbient | 0 < x 0 ^ 2 + x 1 ^ 2}

@[simp] theorem mem_ellipsoidOpenU₀_iff (x : EllipsoidAmbient) :
    x ∈ ellipsoidOpenU₀ ↔ 0 < x 0 ^ 2 + x 1 ^ 2 := Iff.rfl

theorem isOpen_ellipsoidOpenU₀ : IsOpen ellipsoidOpenU₀ :=
  isOpen_lt continuous_const
    (((EuclideanSpace.proj 0).continuous.pow 2).add ((EuclideanSpace.proj 1).continuous.pow 2))

/-- Open domain `U = ellipsoidCoe ⁻¹' ellipsoidOpenU₀` on `Ellipsoid ha ha one_pos`. -/
def ellipsoidOpenU {a : ℝ} (ha : 0 < a) : Set (Ellipsoid ha ha one_pos) :=
  (ellipsoidCoe (hA := ha) (hB := ha) (hC := one_pos)) ⁻¹' ellipsoidOpenU₀

@[simp] theorem mem_ellipsoidOpenU_iff {a : ℝ} (ha : 0 < a) (p : Ellipsoid ha ha one_pos) :
    p ∈ ellipsoidOpenU ha ↔ ellipsoidCoe p ∈ ellipsoidOpenU₀ := Iff.rfl

theorem isOpen_ellipsoidOpenU {a : ℝ} (ha : 0 < a) : IsOpen (ellipsoidOpenU ha) :=
  (contMDiff_ellipsoidCoe ha ha one_pos).continuous.isOpen_preimage _ isOpen_ellipsoidOpenU₀

/-- Explicit Euclidean moving frame `{b¹, b², b³}` on `ellipsoidOpenU₀`, with
`r = √(x₀² + x₁²)` and `N = √(x₀² + x₁² + a⁴ x₂²)`. -/
def ellipsoidFrameB (a : ℝ) (x : EllipsoidAmbient) : Fin 3 → EllipsoidAmbient :=
  let r := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
  let N := Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + a ^ 4 * x 2 ^ 2)
  ![!₂[-x 1 / r, x 0 / r, 0],
    !₂[a ^ 2 * x 0 * x 2 / (r * N), a ^ 2 * x 1 * x 2 / (r * N), -r / N],
    !₂[x 0 / N, x 1 / N, a ^ 2 * x 2 / N]]

theorem ellipsoidFrameB_zero (a : ℝ) (x : EllipsoidAmbient) :
    ellipsoidFrameB a x 0 =
      !₂[-x 1 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2), x 0 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2), 0] := (rfl)

theorem ellipsoidFrameB_one (a : ℝ) (x : EllipsoidAmbient) :
    ellipsoidFrameB a x 1 =
      let r := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
      let N := Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + a ^ 4 * x 2 ^ 2)
      !₂[a ^ 2 * x 0 * x 2 / (r * N), a ^ 2 * x 1 * x 2 / (r * N), -r / N] := (rfl)

theorem ellipsoidFrameB_two (a : ℝ) (x : EllipsoidAmbient) :
    ellipsoidFrameB a x 2 =
      let N := Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + a ^ 4 * x 2 ^ 2)
      !₂[x 0 / N, x 1 / N, a ^ 2 * x 2 / N] := (rfl)

/-- Coordinate vectors of `\label{kehys}` in `y = (y₁, y₂, y₃)`-space. -/
def ellipsoidCoordFrameKehys (a : ℝ) (y : Fin 3 → ℝ) : Fin 3 → (Fin 3 → ℝ) :=
  ![(1 / (a * y 2 * Real.sin (y 1))) • Pi.single 0 1,
    (1 / (y 2 * ellipsoidLambda a (y 1))) • Pi.single 1 1,
    ((1 - a ^ 2) * Real.sin (2 * y 1) / (2 * a * y 2 * ellipsoidLambda a (y 1))) •
      Pi.single 1 1 + (ellipsoidLambda a (y 1) / a) • Pi.single 2 1]

/-- Orthonormality of `ellipsoidFrameB a x` at every `x ∈ ellipsoidOpenU₀`. -/
theorem orthonormal_ellipsoidFrameB (a : ℝ) {x : EllipsoidAmbient} (hx : x ∈ ellipsoidOpenU₀) :
    Orthonormal ℝ (ellipsoidFrameB a x) := by
  rw [mem_ellipsoidOpenU₀_iff] at hx
  have hN2 : 0 < x 0 ^ 2 + x 1 ^ 2 + a ^ 4 * x 2 ^ 2 := add_pos_of_pos_of_nonneg hx (by positivity)
  have hr_ne : Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ≠ 0 := (Real.sqrt_pos_of_pos hx).ne'
  have hN_ne : Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + a ^ 4 * x 2 ^ 2) ≠ 0 :=
    (Real.sqrt_pos_of_pos hN2).ne'
  have hr_sq : Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt hx.le
  have hr4 : Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ^ 4 = (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by
    linear_combination (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ^ 2 + x 0 ^ 2 + x 1 ^ 2) * hr_sq
  have hN_sq : Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + a ^ 4 * x 2 ^ 2) ^ 2 =
      x 0 ^ 2 + x 1 ^ 2 + a ^ 4 * x 2 ^ 2 := Real.sq_sqrt hN2.le
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [ellipsoidFrameB, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq] <;>
    field_simp [hr_ne, hN_ne] <;> (try simp only [hr_sq, hr4, hN_sq]) <;> ring

/-- When `a > 0`, `y₃ > 0`, and `sin y₂ > 0`, `ψ(y)` lies in `ellipsoidOpenU₀`. -/
theorem ellipsoidSphericalMap_mem_openU₀ {a : ℝ} (ha : 0 < a) {y : Fin 3 → ℝ}
    (hy₃ : 0 < y 2) (hy₂ : 0 < Real.sin (y 1)) :
    ellipsoidSphericalMap a y ∈ ellipsoidOpenU₀ := by
  rw [mem_ellipsoidOpenU₀_iff]
  have hsq : ellipsoidSphericalMap a y 0 ^ 2 + ellipsoidSphericalMap a y 1 ^ 2 =
      (a * y 2 * Real.sin (y 1)) ^ 2 := by
    simp only [ellipsoidSphericalMap_apply_zero, ellipsoidSphericalMap_apply_one]
    linear_combination (a * y 2 * Real.sin (y 1)) ^ 2 * Real.cos_sq_add_sin_sq (y 0)
  rw [hsq]; positivity

/-- Closed-form expression of `ellipsoidFrameB a (ψ y)` for `a > 0, y₃ > 0, sin y₂ > 0`. -/
theorem ellipsoidFrameB_sphericalMap {a : ℝ} (ha : 0 < a) {y : Fin 3 → ℝ}
    (hy₃ : 0 < y 2) (hy₂ : 0 < Real.sin (y 1)) :
    let lam := ellipsoidLambda a (y 1)
    ellipsoidFrameB a (ellipsoidSphericalMap a y) 0 = !₂[-Real.sin (y 0), Real.cos (y 0), 0] ∧
      ellipsoidFrameB a (ellipsoidSphericalMap a y) 1 =
        !₂[a * Real.cos (y 0) * Real.cos (y 1) / lam,
          a * Real.sin (y 0) * Real.cos (y 1) / lam, -Real.sin (y 1) / lam] ∧
      ellipsoidFrameB a (ellipsoidSphericalMap a y) 2 =
        !₂[Real.cos (y 0) * Real.sin (y 1) / lam,
          Real.sin (y 0) * Real.sin (y 1) / lam, a * Real.cos (y 1) / lam] := by
  intro lam
  set x := ellipsoidSphericalMap a y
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
  · rw [ellipsoidFrameB_zero, hr_eq]
    ext k; fin_cases k <;> simp [x] <;> field_simp [ha_ne, hy₃_ne, hy₂_ne]
  · rw [ellipsoidFrameB_one]; dsimp only; rw [hr_eq, hN_eq]
    ext k; fin_cases k <;> simp [x] <;> field_simp [ha_ne, hy₃_ne, hy₂_ne, hlam_ne]
  · rw [ellipsoidFrameB_two]; dsimp only; rw [hN_eq]
    ext k; fin_cases k <;> simp [x] <;> field_simp [ha_ne, hy₃_ne, hlam_ne]

private def ellipsoidSphericalMapDeriv (a : ℝ) (y : Fin 3 → ℝ) :
    (Fin 3 → ℝ) →L[ℝ] EllipsoidAmbient :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun k : Fin 3 ↦
      match k with
      | 0 => (-a * y 2 * Real.sin (y 0) * Real.sin (y 1)) • ContinuousLinearMap.proj (0 : Fin 3) +
          (a * y 2 * Real.cos (y 0) * Real.cos (y 1)) • ContinuousLinearMap.proj (1 : Fin 3) +
          (a * Real.cos (y 0) * Real.sin (y 1)) • ContinuousLinearMap.proj (2 : Fin 3)
      | 1 => (a * y 2 * Real.cos (y 0) * Real.sin (y 1)) • ContinuousLinearMap.proj (0 : Fin 3) +
          (a * y 2 * Real.sin (y 0) * Real.cos (y 1)) • ContinuousLinearMap.proj (1 : Fin 3) +
          (a * Real.sin (y 0) * Real.sin (y 1)) • ContinuousLinearMap.proj (2 : Fin 3)
      | 2 => (-y 2 * Real.sin (y 1)) • ContinuousLinearMap.proj (1 : Fin 3) +
          Real.cos (y 1) • ContinuousLinearMap.proj (2 : Fin 3))

private lemma hasFDerivAt_ellipsoidSphericalMap (a : ℝ) (y : Fin 3 → ℝ) :
    HasFDerivAt (ellipsoidSphericalMap a) (ellipsoidSphericalMapDeriv a y) y := by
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
      (by ext v; simp [p0, p1, p2]; ring)
  have h1 : HasFDerivAt (fun z : Fin 3 → ℝ ↦ a * z 2 * Real.sin (z 0) * Real.sin (z 1))
      ((a * y 2 * Real.cos (y 0) * Real.sin (y 1)) • p0 +
        (a * y 2 * Real.sin (y 0) * Real.cos (y 1)) • p1 +
        (a * Real.sin (y 0) * Real.sin (y 1)) • p2) y :=
    (((p2.hasFDerivAt.const_mul a).mul hs0).mul hs1).congr_fderiv
      (by ext v; simp [p0, p1, p2]; ring)
  have h2 : HasFDerivAt (fun z : Fin 3 → ℝ ↦ z 2 * Real.cos (z 1))
      ((-y 2 * Real.sin (y 1)) • p1 + Real.cos (y 1) • p2) y :=
    (p2.hasFDerivAt.mul hc1).congr_fderiv (by ext v; simp [p1, p2]; ring)
  have hpi : HasFDerivAt (fun z : Fin 3 → ℝ ↦ fun k : Fin 3 ↦ ellipsoidSphericalMap a z k)
      (ContinuousLinearMap.pi fun k : Fin 3 ↦
        match k with
        | 0 => (-a * y 2 * Real.sin (y 0) * Real.sin (y 1)) • p0 +
            (a * y 2 * Real.cos (y 0) * Real.cos (y 1)) • p1 +
            (a * Real.cos (y 0) * Real.sin (y 1)) • p2
        | 1 => (a * y 2 * Real.cos (y 0) * Real.sin (y 1)) • p0 +
            (a * y 2 * Real.sin (y 0) * Real.cos (y 1)) • p1 +
            (a * Real.sin (y 0) * Real.sin (y 1)) • p2
        | 2 => (-y 2 * Real.sin (y 1)) • p1 + Real.cos (y 1) • p2) y :=
    hasFDerivAt_pi.mpr fun k ↦ by fin_cases k; exacts [h0, h1, h2]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap
    |>.hasFDerivAt.comp y hpi

/-- **Pushforward of `\label{kehys}`**: for `a > 0`, `y₃ > 0`, and `sin y₂ > 0`, `dψ(y)` sends
the spherical coordinate frame `\label{kehys}` identically to `ellipsoidFrameB a (ψ y)`. -/
theorem fderiv_ellipsoidSphericalMap_kehys {a : ℝ} (ha : 0 < a) {y : Fin 3 → ℝ}
    (hy₃ : 0 < y 2) (hy₂ : 0 < Real.sin (y 1)) (i : Fin 3) :
    fderiv ℝ (ellipsoidSphericalMap a) y (ellipsoidCoordFrameKehys a y i) =
      ellipsoidFrameB a (ellipsoidSphericalMap a y) i := by
  obtain ⟨hb0, hb1, hb2⟩ := ellipsoidFrameB_sphericalMap ha hy₃ hy₂
  rw [(hasFDerivAt_ellipsoidSphericalMap a y).fderiv]
  have htrig : Real.cos (y 1) ^ 2 + Real.sin (y 1) ^ 2 = 1 := Real.cos_sq_add_sin_sq (y 1)
  have ha_ne : a ≠ 0 := ha.ne'
  have hy₃_ne : y 2 ≠ 0 := hy₃.ne'
  have hy₂_ne : Real.sin (y 1) ≠ 0 := hy₂.ne'
  have hlam_ne : ellipsoidLambda a (y 1) ≠ 0 := (ellipsoidLambda_pos ha (y 1)).ne'
  fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [hb0]; ext k; fin_cases k <;>
      simp [ellipsoidSphericalMapDeriv, ellipsoidCoordFrameKehys] <;>
      field_simp [ha_ne, hy₃_ne, hy₂_ne]
  · rw [hb1]; ext k; fin_cases k <;>
      simp [ellipsoidSphericalMapDeriv, ellipsoidCoordFrameKehys] <;>
      field_simp [hy₃_ne, hlam_ne]
  · rw [hb2]; ext k; fin_cases k <;>
      simp [ellipsoidSphericalMapDeriv, ellipsoidCoordFrameKehys, Real.sin_two_mul] <;>
      field_simp [ha_ne, hy₃_ne, hlam_ne] <;>
      rw [ellipsoidLambda_sq]
    · linear_combination Real.cos (y 0) * htrig
    · linear_combination Real.sin (y 0) * htrig
    · linear_combination Real.cos (y 1) * a ^ 2 * htrig

/-- Smoothness of `ellipsoidFrameB a` on `ellipsoidOpenU₀`. -/
theorem contDiffOn_ellipsoidFrameB (a : ℝ) (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun x : EllipsoidAmbient ↦ ellipsoidFrameB a x i) ellipsoidOpenU₀ := by
  intro x hx
  rw [mem_ellipsoidOpenU₀_iff] at hx
  have hp (j : Fin 3) : ContDiffAt ℝ ∞ (fun z : EllipsoidAmbient ↦ z j) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt
  have hr2 : ContDiffAt ℝ ∞ (fun z : EllipsoidAmbient ↦ z 0 ^ 2 + z 1 ^ 2) x :=
    ((hp 0).pow 2).add ((hp 1).pow 2)
  have hN_pos : 0 < x 0 ^ 2 + x 1 ^ 2 + a ^ 4 * x 2 ^ 2 :=
    add_pos_of_pos_of_nonneg hx (by positivity)
  have hr : ContDiffAt ℝ ∞ (fun z : EllipsoidAmbient ↦ Real.sqrt (z 0 ^ 2 + z 1 ^ 2)) x :=
    (Real.contDiffAt_sqrt hx.ne').comp x hr2
  have hN : ContDiffAt ℝ ∞
      (fun z : EllipsoidAmbient ↦ Real.sqrt (z 0 ^ 2 + z 1 ^ 2 + a ^ 4 * z 2 ^ 2)) x :=
    (Real.contDiffAt_sqrt hN_pos.ne').comp x (hr2.add (contDiffAt_const.mul ((hp 2).pow 2)))
  have hr_ne : Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ≠ 0 := (Real.sqrt_pos_of_pos hx).ne'
  have hN_ne : Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + a ^ 4 * x 2 ^ 2) ≠ 0 :=
    (Real.sqrt_pos_of_pos hN_pos).ne'
  have hpi : ContDiffAt ℝ ∞
      (fun z : EllipsoidAmbient ↦ fun k : Fin 3 ↦ ellipsoidFrameB a z i k) x := by
    refine contDiffAt_pi.mpr fun k ↦ ?_
    fin_cases i <;> fin_cases k <;>
      dsimp only [ellipsoidFrameB, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
    exacts [(hp 1).neg.div hr hr_ne, (hp 0).div hr hr_ne, contDiffAt_const,
      ((contDiffAt_const.mul (hp 0)).mul (hp 2)).div (hr.mul hN) (mul_ne_zero hr_ne hN_ne),
      ((contDiffAt_const.mul (hp 1)).mul (hp 2)).div (hr.mul hN) (mul_ne_zero hr_ne hN_ne),
      hr.neg.div hN hN_ne, (hp 0).div hN hN_ne, (hp 1).div hN hN_ne,
      (contDiffAt_const.mul (hp 2)).div hN hN_ne]
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.contDiffAt.comp x
    hpi).contDiffWithinAt

private lemma contMDiffOn_of_contDiffOn_modelSpace {u : EllipsoidAmbient → EllipsoidAmbient}
    {s : Set EllipsoidAmbient} (hu : ContDiffOn ℝ ∞ u s) :
    ContMDiffOn 𝓘(ℝ, EllipsoidAmbient) 𝓘(ℝ, EllipsoidAmbient).tangent ∞
      (T% (fun x : EllipsoidAmbient ↦
        ((tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) x).symm (u x) :
          TangentSpace 𝓘(ℝ, EllipsoidAmbient) x))) s := by
  have hpair : ContMDiffOn 𝓘(ℝ, EllipsoidAmbient)
      (𝓘(ℝ, EllipsoidAmbient).prod 𝓘(ℝ, EllipsoidAmbient)) ∞
      (fun x : EllipsoidAmbient ↦ (x, u x)) s := contMDiffOn_id.prodMk hu.contMDiffOn
  rw [chartedSpaceSelf_prod] at hpair
  exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp_contMDiffOn hpair).congr
    fun _ _ ↦ by simp only [tangentBundleModelSpaceHomeomorph_coe_symm, TotalSpace.toProd]; rfl

private def ellipsoidSphereScaledVec (a : ℝ) (i : Fin 2) (q : UnitSphereTwo) : EllipsoidAmbient :=
  ellipsoidScale a⁻¹ a⁻¹ 1 (ellipsoidFrameB a (ellipsoidImmersion a a 1 q) i.castSucc)

private lemma inner_coe_ellipsoidSphereScaledVec {a : ℝ} (ha : 0 < a) (i : Fin 2)
    (q : UnitSphereTwo) :
    inner ℝ (q : EllipsoidAmbient) (ellipsoidSphereScaledVec a i q) = 0 := by
  set u : EllipsoidAmbient := (q : EllipsoidAmbient)
  set x : EllipsoidAmbient := ellipsoidImmersion a a 1 q
  have hx0 : x 0 = a * u 0 := (rfl)
  have hx1 : x 1 = a * u 1 := (rfl)
  have hx2 : x 2 = u 2 := by simp [x, u, ellipsoidImmersion_apply]
  have ha_ne : a ≠ 0 := ha.ne'
  fin_cases i
  · change inner ℝ u (ellipsoidScale a⁻¹ a⁻¹ 1 (ellipsoidFrameB a x 0)) = 0
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
      ellipsoidScale_apply, ellipsoidWeight_zero, ellipsoidWeight_one, ellipsoidWeight_two,
      ellipsoidFrameB_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, hx0, hx1]; ring
  · change inner ℝ u (ellipsoidScale a⁻¹ a⁻¹ 1 (ellipsoidFrameB a x 1)) = 0
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
      ellipsoidScale_apply, ellipsoidWeight_zero, ellipsoidWeight_one, ellipsoidWeight_two,
      ellipsoidFrameB_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    set r := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
    set N := Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + a ^ 4 * x 2 ^ 2)
    by_cases hr : r = 0
    · simp [hr]
    · by_cases hN : N = 0
      · simp [hN]
      · have hr_sq : r ^ 2 = a ^ 2 * (u 0 ^ 2 + u 1 ^ 2) := by
          dsimp only [r]; rw [Real.sq_sqrt (by positivity), hx0, hx1]; ring
        rw [hx0, hx1, hx2]; field_simp [ha_ne, hr, hN]; linear_combination u 2 * hr_sq.symm

private def ellipsoidSphereFrameBZ {a : ℝ} (ha : 0 < a) (i : Fin 2) (q : UnitSphereTwo) :
    TangentSpace (𝓡 2) q :=
  (TauCeti.sphereTangentEquiv q).symm
    ⟨ellipsoidSphereScaledVec a i q,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        (inner_coe_ellipsoidSphereScaledVec ha i q)⟩

private lemma contMDiffOn_ellipsoidSphereFrameBZ {a : ℝ} (ha : 0 < a) (i : Fin 2) :
    ContMDiffOn (𝓡 2) (𝓡 2).tangent ∞ (T% (ellipsoidSphereFrameBZ ha i))
      ((ellipsoidImmersion a a 1) ⁻¹' ellipsoidOpenU₀) := by
  let S2 := sphere (0 : EllipsoidAmbient) 1
  let e : Fin 3 → EllipsoidAmbient := ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1]]
  have hcoe : ContMDiff (𝓡 2) 𝓘(ℝ, EllipsoidAmbient) ∞ ((↑) : S2 → EllipsoidAmbient) :=
    (contMDiff_coe_sphere (E := EllipsoidAmbient) (n := 2) (m := ω)).of_le le_top
  have hw_cmd : ContMDiffOn (𝓡 2) 𝓘(ℝ, EllipsoidAmbient) ∞ (ellipsoidSphereScaledVec a i)
      ((ellipsoidImmersion a a 1) ⁻¹' ellipsoidOpenU₀) :=
    ((ellipsoidScale a⁻¹ a⁻¹ 1).contDiff.contMDiff.of_le le_top).comp_contMDiffOn
      ((contDiffOn_ellipsoidFrameB a i.castSucc).contMDiffOn.comp
        ((contMDiff_ellipsoidImmersion a a 1).of_le le_top).contMDiffOn (fun _ h ↦ h))
  have hsec (k : Fin 3) : ContMDiffOn (𝓡 2) (𝓡 2).tangent ∞
      (T% (fun q : S2 ↦ (ellipsoidSphereScaledVec a i q k) • TauCeti.Manifold.mgradient (𝓡 2)
        (fun q' : S2 ↦ inner ℝ (e k) (q' : EllipsoidAmbient)) q))
      ((ellipsoidImmersion a a 1) ⁻¹' ellipsoidOpenU₀) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contMDiff.comp_contMDiffOn hw_cmd).smul_section
      (TauCeti.Manifold.contMDiff_mgradient
        ((innerSL ℝ (e k)).contDiff.contMDiff.comp hcoe)).contMDiffOn
  have heq : ellipsoidSphereFrameBZ ha i = fun q : S2 ↦
      ∑ k : Fin 3, (ellipsoidSphereScaledVec a i q k) • TauCeti.Manifold.mgradient (𝓡 2)
        (fun q' : S2 ↦ inner ℝ (e k) (q' : EllipsoidAmbient)) q := by
    funext q; apply injective_mvfderiv_subtypeVal_sphere q
    rw [mvfderiv_apply_eq_mfderiv_apply, ← TauCeti.coe_sphereTangentEquiv_apply,
      ellipsoidSphereFrameBZ, LinearIsometryEquiv.apply_symm_apply, Fin.sum_univ_three,
      map_add, map_add, map_smul, map_smul, map_smul,
      TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere,
      TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere,
      TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere]
    have horth := inner_coe_ellipsoidSphereScaledVec ha i q
    have hek (k : Fin 3) : inner ℝ (e k) (q : EllipsoidAmbient) = (q : EllipsoidAmbient) k := by
      fin_cases k <;> simp [e, PiLp.inner_apply, Fin.sum_univ_three]
    rw [PiLp.inner_apply, Fin.sum_univ_three] at horth
    simp only [RCLike.inner_apply, conj_trivial] at horth
    ext j; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hek]
    fin_cases j <;>
      simp only [e, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    exacts [by linear_combination (q : EllipsoidAmbient) 0 * horth,
      by linear_combination (q : EllipsoidAmbient) 1 * horth,
      by linear_combination (q : EllipsoidAmbient) 2 * horth]
  rw [heq]; exact ContMDiffOn.sum_section fun k _ ↦ hsec k

private def ellipsoidFrameBZ {a : ℝ} (ha : 0 < a) (i : Fin 2) (p : Ellipsoid ha ha one_pos) :
    TangentSpace (𝓡 2) p :=
  mfderiv (𝓡 2) (𝓡 2) (WithMetric.toWithMetric (ellipsoidMetric ha ha one_pos)) p.ofWithMetric
    (ellipsoidSphereFrameBZ ha i p.ofWithMetric)

private lemma mfderiv_ellipsoidCoe_frameBZ {a : ℝ} (ha : 0 < a) (p : Ellipsoid ha ha one_pos)
    (i : Fin 2) :
    mfderiv (𝓡 2) 𝓘(ℝ, EllipsoidAmbient) (ellipsoidCoe (hA := ha) (hB := ha) (hC := one_pos)) p
      (ellipsoidFrameBZ ha i p) =
      (tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) (ellipsoidCoe p)).symm
        (ellipsoidFrameB a (ellipsoidCoe p) i.castSucc) := by
  apply (tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) (ellipsoidCoe p)).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change mvfderiv (𝓡 2) (ellipsoidCoe (hA := ha) (hB := ha) (hC := one_pos)) p
    (ellipsoidFrameBZ ha i p) = _
  rw [ellipsoidCoe_def, WithMetric.mvfderiv_comp_ofWithMetric_apply, ellipsoidFrameBZ,
    WithMetric.mfderiv_ofWithMetric_apply, WithMetric.mfderiv_toWithMetric_apply,
    mvfderiv_ellipsoidImmersion, ContinuousLinearMap.comp_apply, mvfderiv_apply_eq_mfderiv_apply,
    ← TauCeti.coe_sphereTangentEquiv_apply, ellipsoidSphereFrameBZ,
    LinearIsometryEquiv.apply_symm_apply]
  change (ellipsoidScale a a 1).comp (ellipsoidScale a⁻¹ a⁻¹ 1)
    (ellipsoidFrameB a (ellipsoidImmersion a a 1 p.ofWithMetric) i.castSucc) = _
  rw [ellipsoidScale_comp, mul_inv_cancel₀ ha.ne', mul_one, ellipsoidScale_one,
    ContinuousLinearMap.id_apply]; rfl

/-- Canonical adapted orthonormal moving frame `{b¹, b², b³}` and `{b_z¹, b_z²}` for the biaxial
ellipsoid `Ellipsoid ha ha one_pos ↪ ℝ³` on `ellipsoidOpenU ha` and `ellipsoidOpenU₀`. -/
def ellipsoidAdaptedFrame {a : ℝ} (ha : 0 < a) :
    AdaptedOrthonormalFrameOn (𝓡 2) 𝓘(ℝ, EllipsoidAmbient)
      (ellipsoidCoe (hA := ha) (hB := ha) (hC := one_pos))
      (ellipsoidOpenU ha) ellipsoidOpenU₀ := by
  have hb_orth : ∀ y ∈ ellipsoidOpenU₀, Orthonormal ℝ
      (fun i ↦ ((tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) y).symm
        (ellipsoidFrameB a y i) : TangentSpace 𝓘(ℝ, EllipsoidAmbient) y)) := fun y hy ↦ by
    rw [orthonormal_iff_ite]; intro i j; rw [TauCeti.Manifold.inner_tangentSpace_vectorSpace]
    exact (orthonormal_iff_ite.mp (orthonormal_ellipsoidFrameB a hy)) i j
  have hbz_orth : ∀ p ∈ ellipsoidOpenU ha, Orthonormal ℝ
      (fun i ↦ ellipsoidFrameBZ ha i p) := fun p hp ↦ by
    rw [orthonormal_iff_ite]; intro i j
    rw [← (isIsometricImmersion_ellipsoidCoe ha ha one_pos).inner_mfderiv,
      mfderiv_ellipsoidCoe_frameBZ, mfderiv_ellipsoidCoe_frameBZ,
      TauCeti.Manifold.inner_tangentSpace_vectorSpace]
    change inner ℝ (ellipsoidFrameB a (ellipsoidCoe p) i.castSucc)
      (ellipsoidFrameB a (ellipsoidCoe p) j.castSucc) = _
    rw [(orthonormal_iff_ite.mp (orthonormal_ellipsoidFrameB a hp)) i.castSucc j.castSucc]
    simp [Fin.castSucc_inj]
  exact
    { dim_eq := by simp
      dim₀_eq := by simp
      isOpen_dom := isOpen_ellipsoidOpenU ha
      isOpen_cod := isOpen_ellipsoidOpenU₀
      mapsTo := fun _ hp ↦ hp
      b := fun i x ↦ (tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) x).symm (ellipsoidFrameB a x i)
      isLocalFrameOn_b :=
        { linearIndependent := fun {y} hy ↦ (hb_orth y hy).linearIndependent
          generating := fun {y} hy ↦ by
            have hspan := (basisOfOrthonormalOfCardEqFinrank (hb_orth y hy) (by simp)).span_eq
            rw [coe_basisOfOrthonormalOfCardEqFinrank] at hspan; exact hspan.ge
          contMDiffOn := fun i ↦
            contMDiffOn_of_contDiffOn_modelSpace (contDiffOn_ellipsoidFrameB a i) }
      orthonormal_b := hb_orth
      bz := ellipsoidFrameBZ ha
      isLocalFrameOn_bz :=
        { linearIndependent := fun {p} hp ↦ (hbz_orth p hp).linearIndependent
          generating := fun {p} hp ↦ by
            have hcard : Fintype.card (Fin 2) = Module.finrank ℝ (TangentSpace (𝓡 2) p) := by
              rw [Fintype.card_fin, TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
            have hspan := (basisOfOrthonormalOfCardEqFinrank (hbz_orth p hp) hcard).span_eq
            rw [coe_basisOfOrthonormalOfCardEqFinrank] at hspan; exact hspan.ge
          contMDiffOn := fun i ↦ by
            let d := WithMetric.diffeomorph (ellipsoidMetric ha ha one_pos) ∞
            refine ((d.symm.contMDiff.contMDiff_tangentMap (by simp)).comp_contMDiffOn
              ((contMDiffOn_ellipsoidSphereFrameBZ ha i).comp d.contMDiff.contMDiffOn
                (fun p hp ↦ by simpa [d, WithMetric.coe_diffeomorph, ellipsoidOpenU,
                  ellipsoidCoe_def] using hp))).congr fun p _ ↦ ?_
            simp only [Function.comp_apply, tangentMap, d, WithMetric.coe_diffeomorph,
              WithMetric.coe_diffeomorph_symm]
            ext1
            · exact WithMetric.toWithMetric_ofWithMetric (ellipsoidMetric ha ha one_pos) p
            · rfl }
      orthonormal_bz := hbz_orth
      tangent_adapted := fun p _ i ↦ mfderiv_ellipsoidCoe_frameBZ ha p i }

@[simp] theorem ellipsoidAdaptedFrame_b_apply {a : ℝ} (ha : 0 < a) (i : Fin 3)
    (x : EllipsoidAmbient) :
    tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) x ((ellipsoidAdaptedFrame ha).b i x) =
      ellipsoidFrameB a x i :=
  (tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) x).apply_symm_apply _

@[simp] theorem ellipsoidAdaptedFrame_b_fromTangentSpace {a : ℝ} (ha : 0 < a) (i : Fin 3)
    (x : EllipsoidAmbient) :
    NormedSpace.fromTangentSpace x ((ellipsoidAdaptedFrame ha).b i x) = ellipsoidFrameB a x i :=
  (tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) x).apply_symm_apply _

/-- Spherical chart `(z₁, z₂) ↦ (cos z₁ sin z₂, sin z₁ sin z₂, cos z₂)` into `UnitSphereTwo`. -/
def ellipsoidUnitSphereChart (z : EuclideanSpace ℝ (Fin 2)) : UnitSphereTwo :=
  ⟨!₂[Real.cos (z 0) * Real.sin (z 1), Real.sin (z 0) * Real.sin (z 1), Real.cos (z 1)], by
    rw [mem_sphere_zero_iff_norm, ← Real.sqrt_sq (norm_nonneg _), Real.sqrt_eq_one,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    linear_combination Real.sin (z 1) ^ 2 * Real.cos_sq_add_sin_sq (z 0) +
      Real.cos_sq_add_sin_sq (z 1)⟩

/-- Surface spherical chart `z ↦ ψ(z₁, z₂, 1)` on `Ellipsoid ha ha one_pos` (`\label{esim}`). -/
def ellipsoidSphericalChart {a : ℝ} (ha : 0 < a) (z : EuclideanSpace ℝ (Fin 2)) :
    Ellipsoid ha ha one_pos :=
  WithMetric.toWithMetric (ellipsoidMetric ha ha one_pos) (ellipsoidUnitSphereChart z)

@[simp] theorem ellipsoidCoe_sphericalChart {a : ℝ} (ha : 0 < a) (z : EuclideanSpace ℝ (Fin 2)) :
    ellipsoidCoe (ellipsoidSphericalChart ha z) = ellipsoidSphericalMap a ![z 0, z 1, 1] := by
  ext k; fin_cases k <;>
    simp only [ellipsoidSphericalChart, ellipsoidUnitSphereChart, ellipsoidCoe_toWithMetric,
      ellipsoidImmersion_apply, ellipsoidWeight_zero,
      ellipsoidWeight_one, ellipsoidWeight_two, ellipsoidSphericalMap_apply_zero,
      ellipsoidSphericalMap_apply_one, ellipsoidSphericalMap_apply_two, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] <;> ring

theorem ellipsoidSphericalChart_mem_openU {a : ℝ} (ha : 0 < a) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : 0 < Real.sin (z 1)) :
    ellipsoidSphericalChart ha z ∈ ellipsoidOpenU ha := by
  rw [mem_ellipsoidOpenU_iff, ellipsoidCoe_sphericalChart]
  exact ellipsoidSphericalMap_mem_openU₀ ha one_pos hz

theorem contMDiff_ellipsoidSphericalChart {a : ℝ} (ha : 0 < a) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (ellipsoidSphericalChart ha) := by
  have hsub : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 2) ↦ (![z 0, z 1, 1] : Fin 3 → ℝ)) := by
    refine contDiff_pi.mpr fun k ↦ ?_
    fin_cases k
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    · exact contDiff_const
  have hfn : (fun z : EuclideanSpace ℝ (Fin 2) ↦ (ellipsoidUnitSphereChart z : EllipsoidAmbient)) =
      ellipsoidSphericalMap 1 ∘
        fun z : EuclideanSpace ℝ (Fin 2) ↦ (![z 0, z 1, 1] : Fin 3 → ℝ) := by
    funext z; ext k; fin_cases k <;> simp [ellipsoidUnitSphereChart]
  have hval : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 2) ↦
      (ellipsoidUnitSphereChart z : EllipsoidAmbient)) := by
    rw [hfn]; exact (contDiff_ellipsoidSphericalMap 1).comp hsub
  have hsph : ContMDiff (𝓡 2) (𝓡 2) ∞ ellipsoidUnitSphereChart :=
    ContMDiff.codRestrict_sphere (n := 2) hval.contMDiff fun z ↦ (ellipsoidUnitSphereChart z).2
  exact WithMetric.contMDiff_toWithMetric.comp hsph

/-- Pushforward of the spherical surface frame `\label{kehys}` (`b_z^1, b_z^2`) under
`ellipsoidSphericalChart ha`. -/
theorem mfderiv_ellipsoidSphericalChart_kehys {a : ℝ} (ha : 0 < a) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : 0 < Real.sin (z 1)) :
    let p := ellipsoidSphericalChart ha z
    let e0 : TangentSpace (𝓡 2) z :=
      (tangentSpaceCastModel (𝓡 2) z).symm (EuclideanSpace.single 0 1)
    let e1 : TangentSpace (𝓡 2) z :=
      (tangentSpaceCastModel (𝓡 2) z).symm (EuclideanSpace.single 1 1)
    mfderiv (𝓡 2) (𝓡 2) (ellipsoidSphericalChart ha) z ((1 / (a * Real.sin (z 1))) • e0) =
        (ellipsoidAdaptedFrame ha).bz 0 p ∧
      mfderiv (𝓡 2) (𝓡 2) (ellipsoidSphericalChart ha) z ((1 / ellipsoidLambda a (z 1)) • e1) =
        (ellipsoidAdaptedFrame ha).bz 1 p := by
  intro p e0 e1
  have hp : p ∈ ellipsoidOpenU ha := ellipsoidSphericalChart_mem_openU ha hz
  have hinj : Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EllipsoidAmbient)
      (ellipsoidCoe (hA := ha) (hB := ha) (hC := one_pos)) p) := fun u v huv ↦ by
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [← (isIsometricImmersion_ellipsoidCoe ha ha one_pos).inner_mfderiv, huv,
      (isIsometricImmersion_ellipsoidCoe ha ha one_pos).inner_mfderiv]
  have hmd_coe : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EllipsoidAmbient)
      (ellipsoidCoe (hA := ha) (hB := ha) (hC := one_pos)) p :=
    ((contMDiff_ellipsoidCoe ha ha one_pos).mdifferentiable (by simp)) p
  have hmd_ch : MDifferentiableAt (𝓡 2) (𝓡 2) (ellipsoidSphericalChart ha) z :=
    ((contMDiff_ellipsoidSphericalChart ha).mdifferentiable (by simp)) z
  let ι : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi ![EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2),
      EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2), 0]
  have hι : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (![w 0, w 1, 1] : Fin 3 → ℝ)) ι z := by
    refine hasFDerivAt_pi.mpr fun k ↦ ?_
    fin_cases k
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
    · exact hasFDerivAt_const 1 z
  have hcomp_eq : (ellipsoidCoe (hA := ha) (hB := ha) (hC := one_pos)) ∘
      ellipsoidSphericalChart ha =
      ellipsoidSphericalMap a ∘ fun w : EuclideanSpace ℝ (Fin 2) ↦ (![w 0, w 1, 1] : Fin 3 → ℝ) :=
    funext (ellipsoidCoe_sphericalChart ha)
  have hpush (v : EuclideanSpace ℝ (Fin 2)) :
      tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) (ellipsoidCoe p)
        (mfderiv (𝓡 2) 𝓘(ℝ, EllipsoidAmbient)
          (ellipsoidCoe (hA := ha) (hB := ha) (hC := one_pos)) p
          (mfderiv (𝓡 2) (𝓡 2) (ellipsoidSphericalChart ha) z
            ((tangentSpaceCastModel (𝓡 2) z).symm v))) =
        fderiv ℝ (ellipsoidSphericalMap a) ![z 0, z 1, 1] (ι v) := by
    change mvfderiv (𝓡 2) (ellipsoidCoe (hA := ha) (hB := ha) (hC := one_pos)) p
      (mfderiv (𝓡 2) (𝓡 2) (ellipsoidSphericalChart ha) z
        ((tangentSpaceCastModel (𝓡 2) z).symm v)) = _
    rw [← mvfderiv_comp_apply z hmd_coe hmd_ch, hcomp_eq]
    change mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (ellipsoidSphericalMap a ∘ fun w : EuclideanSpace ℝ (Fin 2) ↦ (![w 0, w 1, 1] : Fin 3 → ℝ)) z
      ((NormedSpace.fromTangentSpace z).symm v) = _
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply,
      (((hasFDerivAt_ellipsoidSphericalMap a ![z 0, z 1, 1]).comp z hι).fderiv),
      (hasFDerivAt_ellipsoidSphericalMap a ![z 0, z 1, 1]).fderiv, ContinuousLinearMap.comp_apply]
  refine ⟨hinj ?_, hinj ?_⟩
  · apply (tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) (ellipsoidCoe p)).injective
    rw [(ellipsoidAdaptedFrame ha).tangent_adapted p hp 0, ellipsoidAdaptedFrame_b_apply]
    have h0 := hpush ((1 / (a * Real.sin (z 1))) • EuclideanSpace.single 0 1)
    rw [map_smul] at h0; rw [h0]
    have hv0 : ι ((1 / (a * Real.sin (z 1))) • EuclideanSpace.single 0 1) =
        ellipsoidCoordFrameKehys a ![z 0, z 1, 1] 0 := by
      ext k; fin_cases k <;> simp [ι, ellipsoidCoordFrameKehys]
    rw [hv0, fderiv_ellipsoidSphericalMap_kehys ha (y := ![z 0, z 1, 1]) one_pos hz 0,
      ← ellipsoidCoe_sphericalChart ha z]; rfl
  · apply (tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) (ellipsoidCoe p)).injective
    rw [(ellipsoidAdaptedFrame ha).tangent_adapted p hp 1, ellipsoidAdaptedFrame_b_apply]
    have h1 := hpush ((1 / ellipsoidLambda a (z 1)) • EuclideanSpace.single 1 1)
    rw [map_smul] at h1; rw [h1]
    have hv1 : ι ((1 / ellipsoidLambda a (z 1)) • EuclideanSpace.single 1 1) =
        ellipsoidCoordFrameKehys a ![z 0, z 1, 1] 1 := by
      ext k; fin_cases k <;> simp [ι, ellipsoidCoordFrameKehys]
    rw [hv1, fderiv_ellipsoidSphericalMap_kehys ha (y := ![z 0, z 1, 1]) one_pos hz 1,
      ← ellipsoidCoe_sphericalChart ha z]; rfl

theorem leviCivitaConnection_ellipsoidAdaptedFrame_b {a : ℝ} (ha : 0 < a)
    {x : EllipsoidAmbient} (hx : x ∈ ellipsoidOpenU₀) (j : Fin 3)
    (v : TangentSpace 𝓘(ℝ, EllipsoidAmbient) x) :
    NormedSpace.fromTangentSpace x
      (leviCivitaConnection 𝓘(ℝ, EllipsoidAmbient) EllipsoidAmbient
        ((ellipsoidAdaptedFrame ha).b j) x v) =
      fderiv ℝ (fun z ↦ ellipsoidFrameB a z j) x (NormedSpace.fromTangentSpace x v) := by
  have hdiff : DifferentiableAt ℝ ((ellipsoidAdaptedFrame ha).b j) x :=
    ((contDiffOn_ellipsoidFrameB a j).contDiffAt
      (isOpen_ellipsoidOpenU₀.mem_nhds hx)).differentiableAt (by simp)
  have hcov := TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space hdiff
    (tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) x v)
  rw [ContinuousLinearEquiv.symm_apply_apply] at hcov
  exact hcov

end Papers.arxiv_2405_11562
