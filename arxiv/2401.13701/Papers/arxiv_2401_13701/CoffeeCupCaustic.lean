module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Todd, Danny Aley, "Using GXWeb for
   Theorem Proving and Mathematical Modelling", arXiv:2401.13701 (v1),
   https://arxiv.org/abs/2401.13701v1, DOI: https://doi.org/10.4204/EPTCS.398.7. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Coffee Cup Caustic (Catacaustic of a Circle)

Formalization of Section 3.4 ("Coffee Cup Caustic") and Figure 3 of Todd and Aley (2024):
- Reflection of rays emanating from an interior point source `C = (0, -a)` off the circle
  centered at `A = (0, 0)` of radius `r > 0` across the radial normal at `B = (r cos t, r sin t)`.
- Implicit equation of each reflected ray and its parameter derivative, whose simultaneous
  vanishing defines the envelope (catacaustic) `K₀`.
- Parametric equations of `K₀`, unique envelope characterization, and tangency of the caustic
  velocity vector to each reflected ray.
- Implicit cardioid equation when the light source lies on the circumference (`a = r`).
- Axial cusps `E` (`t = -π / 2`) and `D` (`t = π / 2`), vanishing of the caustic velocity at
  both cusps, exact inner-product factorization `⟪E - F, D - F⟫`, and the right-angle
  equivalence `∠ E F D = π / 2 ↔ sin t = -a / r` (corresponding to a horizontal incident ray `CB`).

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open scoped EuclideanGeometry

namespace Papers.arxiv_2401_13701.CoffeeCupCaustic

/-- The Euclidean plane `ℝ²`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Helper constructor for points and vectors in `Plane` from Cartesian coordinates. -/
def mkPlane (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

@[simp]
theorem mkPlane_zero (x y : ℝ) : mkPlane x y 0 = x := by simp [mkPlane]

@[simp]
theorem mkPlane_one (x y : ℝ) : mkPlane x y 1 = y := by simp [mkPlane]

/-- Center `A = (0, 0)` of the reflecting circle. -/
def centerA : Plane := mkPlane 0 0

/-- Point light source `C = (0, -a)` at distance `a` below the circle center. -/
def sourceC (a : ℝ) : Plane := mkPlane 0 (-a)

/-- Reflection point `B(t) = (r cos t, r sin t)` on the circle of radius `r`. -/
def circlePoint (r t : ℝ) : Plane := mkPlane (r * Real.cos t) (r * Real.sin t)

/-- Unit outward radial normal `(cos t, sin t)` at `B(t)`. -/
def radialNormal (t : ℝ) : Plane := mkPlane (Real.cos t) (Real.sin t)

/-- Incident ray direction vector `B(t) - C` from the light source to the reflection point. -/
def incidentVec (a r t : ℝ) : Plane := circlePoint r t - sourceC a

/-- Reflected ray direction obtained by reflecting `incidentVec a r t` across `radialNormal t`. -/
def reflectedRayVec (a r t : ℝ) : Plane :=
  incidentVec a r t - (2 * inner ℝ (incidentVec a r t) (radialNormal t)) • radialNormal t

/-- Implicit linear equation `L(t; x, y) = 0` of the reflected ray at parameter `t`. -/
def reflectedRayLine (a r t x y : ℝ) : ℝ :=
  x * (r * Real.sin t - a * Real.cos (2 * t)) -
    y * (r * Real.cos t + a * Real.sin (2 * t)) + a * r * Real.cos t

/-- Partial derivative `∂L/∂t` of the reflected ray equation with respect to `t`. -/
def reflectedRayLineDeriv (a r t x y : ℝ) : ℝ :=
  x * (r * Real.cos t + 2 * a * Real.sin (2 * t)) -
    y * (-r * Real.sin t + 2 * a * Real.cos (2 * t)) - a * r * Real.sin t

/-- Common denominator `2a² + r² + 3ar sin t` in the parametric equations of the caustic. -/
def causticDenom (a r t : ℝ) : ℝ := 2 * a ^ 2 + r ^ 2 + 3 * a * r * Real.sin t

/-- Parametric point `F(t)` on the catacaustic curve `K₀`. -/
def causticPoint (a r t : ℝ) : Plane :=
  mkPlane
    (2 * a ^ 2 * r * Real.cos t ^ 3 / causticDenom a r t)
    (a * r * (2 * r + 3 * a * Real.sin t + a * Real.sin (3 * t)) / (2 * causticDenom a r t))

/-- Derivative vector `F'(t)` of the parametric catacaustic `causticPoint a r` at `t`. -/
def causticDeriv (a r t : ℝ) : Plane :=
  let c := -6 * a ^ 2 * r * Real.cos t * (a + r * Real.sin t) / causticDenom a r t ^ 2
  mkPlane (c * (r * Real.cos t + a * Real.sin (2 * t)))
    (c * (r * Real.sin t - a * Real.cos (2 * t)))

/-- Upper axial cusp `E = (0, ar / (r - 2a))` corresponding to `t = -π / 2`. -/
def cuspE (a r : ℝ) : Plane := mkPlane 0 (a * r / (r - 2 * a))

/-- Lower axial cusp `D = (0, ar / (r + 2a))` corresponding to `t = π / 2`. -/
def cuspD (a r : ℝ) : Plane := mkPlane 0 (a * r / (r + 2 * a))

private theorem plane_ext {u v : Plane} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private theorem plane_inner (u v : Plane) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, mul_comm]

private theorem plane_norm_sq (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, plane_inner]
  ring

private theorem cos_sq_eq (t : ℝ) : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := by
  linear_combination Real.cos_sq_add_sin_sq t

private theorem cos_cube_eq (t : ℝ) : Real.cos t ^ 3 = Real.cos t * (1 - Real.sin t ^ 2) := by
  calc Real.cos t ^ 3 = Real.cos t * Real.cos t ^ 2 := by ring
    _ = Real.cos t * (1 - Real.sin t ^ 2) := by rw [cos_sq_eq]

private theorem cos_four_eq (t : ℝ) : Real.cos t ^ 4 = (1 - Real.sin t ^ 2) ^ 2 := by
  calc Real.cos t ^ 4 = (Real.cos t ^ 2) ^ 2 := by ring
    _ = (1 - Real.sin t ^ 2) ^ 2 := by rw [cos_sq_eq]

private theorem cos_six_eq (t : ℝ) : Real.cos t ^ 6 = (1 - Real.sin t ^ 2) ^ 3 := by
  calc Real.cos t ^ 6 = (Real.cos t ^ 2) ^ 3 := by ring
    _ = (1 - Real.sin t ^ 2) ^ 3 := by rw [cos_sq_eq]

private theorem hasDerivAt_mkPlane {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ mkPlane (f s) (g s)) (mkPlane f' g') t := by
  have heq : (fun s ↦ mkPlane (f s) (g s)) =
      fun s ↦ f s • mkPlane 1 0 + g s • mkPlane 0 1 := by
    ext s i; fin_cases i <;> simp [mkPlane]
  rw [heq]
  convert (hf.smul_const (mkPlane 1 0)).add (hg.smul_const (mkPlane 0 1)) using 1
  apply plane_ext <;> simp

/-- Every point `circlePoint r t` lies at distance `r` from the center `centerA`. -/
theorem dist_centerA_circlePoint {r : ℝ} (hr : 0 < r) (t : ℝ) :
    dist centerA (circlePoint r t) = r := by
  have hsq : dist centerA (circlePoint r t) ^ 2 = r ^ 2 := by
    rw [dist_eq_norm, plane_norm_sq]
    simp only [PiLp.sub_apply, centerA, circlePoint, mkPlane_zero, mkPlane_one]
    have htrig := Real.cos_sq_add_sin_sq t
    linear_combination r ^ 2 * htrig
  nlinarith [dist_nonneg (x := centerA) (y := circlePoint r t)]

/-- The light source `sourceC a` lies at distance `a` from the center `centerA`. -/
theorem dist_centerA_sourceC {a : ℝ} (ha : 0 < a) :
    dist centerA (sourceC a) = a := by
  have hsq : dist centerA (sourceC a) ^ 2 = a ^ 2 := by
    rw [dist_eq_norm, plane_norm_sq]
    simp [centerA, sourceC]
  nlinarith [dist_nonneg (x := centerA) (y := sourceC a)]

private theorem inner_incident_normal (a r t : ℝ) :
    inner ℝ (incidentVec a r t) (radialNormal t) = r + a * Real.sin t := by
  rw [plane_inner]
  simp only [PiLp.sub_apply, incidentVec, circlePoint, sourceC, radialNormal,
    mkPlane_zero, mkPlane_one]
  have htrig := Real.cos_sq_add_sin_sq t
  linear_combination r * htrig

private theorem reflectedRayVec_zero (a r t : ℝ) :
    reflectedRayVec a r t 0 = -(r * Real.cos t + a * Real.sin (2 * t)) := by
  rw [reflectedRayVec, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inner_incident_normal]
  simp only [PiLp.sub_apply, incidentVec, circlePoint, sourceC, radialNormal,
    mkPlane_zero, Real.sin_two_mul]
  ring

private theorem reflectedRayVec_one (a r t : ℝ) :
    reflectedRayVec a r t 1 = -(r * Real.sin t - a * Real.cos (2 * t)) := by
  rw [reflectedRayVec, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inner_incident_normal]
  simp only [PiLp.sub_apply, incidentVec, circlePoint, sourceC, radialNormal,
    mkPlane_one, Real.cos_two_mul]
  have htrig := Real.cos_sq_add_sin_sq t
  linear_combination -2 * a * htrig

/-- Every point on the reflected ray `circlePoint r t + s • reflectedRayVec a r t` satisfies the
implicit line equation `reflectedRayLine a r t x y = 0`. -/
theorem reflectedRay_mem_line (a r t s : ℝ) :
    let P := circlePoint r t + s • reflectedRayVec a r t
    reflectedRayLine a r t (P 0) (P 1) = 0 := by
  intro P
  have hP0 : P 0 = r * Real.cos t - s * (r * Real.cos t + a * Real.sin (2 * t)) := by
    simp [P, circlePoint, reflectedRayVec_zero]; ring
  have hP1 : P 1 = r * Real.sin t - s * (r * Real.sin t - a * Real.cos (2 * t)) := by
    simp [P, circlePoint, reflectedRayVec_one]; ring
  rw [reflectedRayLine, hP0, hP1, Real.sin_two_mul, Real.cos_two_mul]
  ring_nf
  simp only [cos_cube_eq]
  ring

/-- Differentiating `reflectedRayLine a r s x y` with respect to `s` at `t` yields
`reflectedRayLineDeriv a r t x y`. -/
theorem hasDerivAt_reflectedRayLine (a r t x y : ℝ) :
    HasDerivAt (fun s ↦ reflectedRayLine a r s x y) (reflectedRayLineDeriv a r t x y) t := by
  have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have hsin2 : HasDerivAt (fun s ↦ Real.sin (2 * s)) (Real.cos (2 * t) * 2) t :=
    (Real.hasDerivAt_sin (2 * t)).comp t h2
  have hcos2 : HasDerivAt (fun s ↦ Real.cos (2 * s)) (-Real.sin (2 * t) * 2) t :=
    (Real.hasDerivAt_cos (2 * t)).comp t h2
  have hA : HasDerivAt (fun s ↦ r * Real.sin s - a * Real.cos (2 * s))
      (r * Real.cos t + 2 * a * Real.sin (2 * t)) t := by
    convert ((Real.hasDerivAt_sin t).const_mul r).sub (hcos2.const_mul a) using 1
    ring
  have hB : HasDerivAt (fun s ↦ r * Real.cos s + a * Real.sin (2 * s))
      (-r * Real.sin t + 2 * a * Real.cos (2 * t)) t := by
    convert ((Real.hasDerivAt_cos t).const_mul r).add (hsin2.const_mul a) using 1
    ring
  have hC : HasDerivAt (fun s ↦ a * r * Real.cos s) (-a * r * Real.sin t) t := by
    convert (Real.hasDerivAt_cos t).const_mul (a * r) using 1
    ring
  convert ((hA.const_mul x).sub (hB.const_mul y)).add hC using 1
  · ext s; simp [reflectedRayLine]
  · simp [reflectedRayLineDeriv]; ring

private theorem linear_system_cramer_x (a r t x y : ℝ) :
    -(causticDenom a r t * x) + 2 * a ^ 2 * r * Real.cos t ^ 3 =
      -(r * Real.sin t - 2 * a * Real.cos (2 * t)) * reflectedRayLine a r t x y -
        (r * Real.cos t + a * Real.sin (2 * t)) * reflectedRayLineDeriv a r t x y := by
  simp only [causticDenom, reflectedRayLine, reflectedRayLineDeriv]
  rw [Real.sin_two_mul, Real.cos_two_mul]
  ring_nf
  rw [cos_four_eq, cos_cube_eq, cos_sq_eq]
  ring

private theorem linear_system_cramer_y (a r t x y : ℝ) :
    2 * causticDenom a r t * y -
        a * r * (2 * r + 3 * a * Real.sin t + a * Real.sin (3 * t)) =
      2 * (-(r * Real.cos t + 2 * a * Real.sin (2 * t)) * reflectedRayLine a r t x y +
        (r * Real.sin t - a * Real.cos (2 * t)) * reflectedRayLineDeriv a r t x y) := by
  simp only [causticDenom, reflectedRayLine, reflectedRayLineDeriv]
  rw [Real.sin_two_mul, Real.cos_two_mul, Real.sin_three_mul]
  ring_nf
  simp only [cos_four_eq, cos_sq_eq]
  ring

/-- Whenever `causticDenom a r t ≠ 0`, `causticPoint a r t` lies on both the reflected ray and
its parameter derivative, and is the unique point `(x, y)` satisfying both equations. -/
theorem causticPoint_iff_envelope {a r t : ℝ} (hD : causticDenom a r t ≠ 0) (x y : ℝ) :
    (reflectedRayLine a r t x y = 0 ∧ reflectedRayLineDeriv a r t x y = 0) ↔
      (x = causticPoint a r t 0 ∧ y = causticPoint a r t 1) := by
  constructor
  · rintro ⟨hL, hLd⟩
    have hx := linear_system_cramer_x a r t x y
    have hy := linear_system_cramer_y a r t x y
    rw [hL, hLd] at hx hy
    have hD2 : 2 * causticDenom a r t ≠ 0 := mul_ne_zero two_ne_zero hD
    simp only [causticPoint, mkPlane_zero, mkPlane_one]
    constructor
    · rw [eq_div_iff hD]
      linear_combination -hx
    · rw [eq_div_iff hD2]
      linear_combination hy
  · rintro ⟨rfl, rfl⟩
    have hD2 : 2 * causticDenom a r t ≠ 0 := mul_ne_zero two_ne_zero hD
    have hcx : causticDenom a r t * causticPoint a r t 0 = 2 * a ^ 2 * r * Real.cos t ^ 3 := by
      simp only [causticPoint, mkPlane_zero]
      exact mul_div_cancel₀ _ hD
    have hcy : 2 * causticDenom a r t * causticPoint a r t 1 =
        a * r * (2 * r + 3 * a * Real.sin t + a * Real.sin (3 * t)) := by
      simp only [causticPoint, mkPlane_one]
      exact mul_div_cancel₀ _ hD2
    have hx := linear_system_cramer_x a r t (causticPoint a r t 0) (causticPoint a r t 1)
    have hy := linear_system_cramer_y a r t (causticPoint a r t 0) (causticPoint a r t 1)
    rw [hcx, neg_add_cancel] at hx
    rw [hcy, sub_self] at hy
    set L := reflectedRayLine a r t (causticPoint a r t 0) (causticPoint a r t 1)
    set Ld := reflectedRayLineDeriv a r t (causticPoint a r t 0) (causticPoint a r t 1)
    have hdetL : -2 * (causticDenom a r t * L) = 0 := by
      have hcomb :
          2 * (r * Real.sin t - a * Real.cos (2 * t)) *
              (-(r * Real.sin t - 2 * a * Real.cos (2 * t)) * L -
                (r * Real.cos t + a * Real.sin (2 * t)) * Ld) +
            (r * Real.cos t + a * Real.sin (2 * t)) *
              (2 * (-(r * Real.cos t + 2 * a * Real.sin (2 * t)) * L +
                (r * Real.sin t - a * Real.cos (2 * t)) * Ld)) = 0 := by
        linear_combination 2 * (r * Real.sin t - a * Real.cos (2 * t)) * hx.symm +
          (r * Real.cos t + a * Real.sin (2 * t)) * hy.symm
      rw [← hcomb]
      simp only [causticDenom]
      rw [Real.sin_two_mul, Real.cos_two_mul]
      ring_nf
      simp only [cos_four_eq, cos_sq_eq]
      ring
    have hL : L = 0 := by
      have hDL : causticDenom a r t * L = 0 := by linarith
      exact (mul_eq_zero.mp hDL).resolve_left hD
    have hdetLd : -2 * (causticDenom a r t * Ld) = 0 := by
      have hcomb :
          2 * (r * Real.cos t + 2 * a * Real.sin (2 * t)) *
              (-(r * Real.sin t - 2 * a * Real.cos (2 * t)) * L -
                (r * Real.cos t + a * Real.sin (2 * t)) * Ld) -
            (r * Real.sin t - 2 * a * Real.cos (2 * t)) *
              (2 * (-(r * Real.cos t + 2 * a * Real.sin (2 * t)) * L +
                (r * Real.sin t - a * Real.cos (2 * t)) * Ld)) = 0 := by
        linear_combination 2 * (r * Real.cos t + 2 * a * Real.sin (2 * t)) * hx.symm -
          (r * Real.sin t - 2 * a * Real.cos (2 * t)) * hy.symm
      rw [← hcomb]
      simp only [causticDenom]
      rw [Real.sin_two_mul, Real.cos_two_mul]
      ring_nf
      simp only [cos_four_eq, cos_sq_eq]
      ring
    have hLd : Ld = 0 := by
      have hDLd : causticDenom a r t * Ld = 0 := by linarith
      exact (mul_eq_zero.mp hDLd).resolve_left hD
    exact ⟨hL, hLd⟩

/-- The derivative of `causticPoint a r` at `t` (where `causticDenom a r t ≠ 0`) is
`causticDeriv a r t`. -/
theorem hasDerivAt_causticPoint {a r t : ℝ} (hD : causticDenom a r t ≠ 0) :
    HasDerivAt (causticPoint a r) (causticDeriv a r t) t := by
  have hD_deriv : HasDerivAt (causticDenom a r) (3 * a * r * Real.cos t) t := by
    unfold causticDenom
    convert ((hasDerivAt_const t (2 * a ^ 2 + r ^ 2)).add
      ((Real.hasDerivAt_sin t).const_mul (3 * a * r))) using 1
    ring
  have hcos_pow : HasDerivAt (fun s ↦ Real.cos s ^ 3)
      (3 * Real.cos t ^ 2 * (-Real.sin t)) t := by
    have hmul : HasDerivAt (fun s ↦ Real.cos s * Real.cos s * Real.cos s)
        ((-Real.sin t * Real.cos t + Real.cos t * (-Real.sin t)) * Real.cos t +
          Real.cos t * Real.cos t * (-Real.sin t)) t :=
      (((Real.hasDerivAt_cos t).mul (Real.hasDerivAt_cos t)).mul (Real.hasDerivAt_cos t))
    convert hmul using 1
    · ext s; ring
    · ring
  have hNx : HasDerivAt (fun s ↦ 2 * a ^ 2 * r * Real.cos s ^ 3)
      (-6 * a ^ 2 * r * Real.cos t ^ 2 * Real.sin t) t := by
    convert hcos_pow.const_mul (2 * a ^ 2 * r) using 1
    ring
  have h3 : HasDerivAt (fun s : ℝ ↦ 3 * s) 3 t := by
    simpa using (hasDerivAt_id t).const_mul (3 : ℝ)
  have hsin3 : HasDerivAt (fun s ↦ Real.sin (3 * s)) (Real.cos (3 * t) * 3) t :=
    (Real.hasDerivAt_sin (3 * t)).comp t h3
  have hNy : HasDerivAt (fun s ↦ a * r * (2 * r + 3 * a * Real.sin s + a * Real.sin (3 * s)))
      (a * r * (3 * a * Real.cos t + 3 * a * Real.cos (3 * t))) t := by
    have hinner : HasDerivAt (fun s ↦ 2 * r + 3 * a * Real.sin s + a * Real.sin (3 * s))
        (3 * a * Real.cos t + 3 * a * Real.cos (3 * t)) t := by
      convert ((hasDerivAt_const t (2 * r)).add
        ((Real.hasDerivAt_sin t).const_mul (3 * a))).add (hsin3.const_mul a) using 1
      ring
    exact hinner.const_mul (a * r)
  have hq0 : HasDerivAt
      (fun s ↦ 2 * a ^ 2 * r * Real.cos s ^ 3 / causticDenom a r s)
      (causticDeriv a r t 0) t := by
    convert hNx.div hD_deriv hD using 1
    simp only [causticDeriv, mkPlane_zero, Real.sin_two_mul]
    rw [div_mul_eq_mul_div, div_eq_div_iff (pow_ne_zero 2 hD) (pow_ne_zero 2 hD)]
    simp only [causticDenom]
    ring_nf
    simp only [cos_four_eq, cos_sq_eq]
    ring
  have hq1 : HasDerivAt
      (fun s ↦ a * r * (2 * r + 3 * a * Real.sin s + a * Real.sin (3 * s)) /
        (2 * causticDenom a r s))
      (causticDeriv a r t 1) t := by
    have h2D : HasDerivAt (fun s ↦ 2 * causticDenom a r s) (2 * (3 * a * r * Real.cos t)) t :=
      hD_deriv.const_mul 2
    have h2D_ne : 2 * causticDenom a r t ≠ 0 := mul_ne_zero two_ne_zero hD
    convert hNy.div h2D h2D_ne using 1
    simp only [causticDeriv, mkPlane_one,
      Real.cos_two_mul, Real.sin_three_mul, Real.cos_three_mul]
    rw [div_mul_eq_mul_div, div_eq_div_iff (pow_ne_zero 2 hD) (pow_ne_zero 2 h2D_ne)]
    simp only [causticDenom]
    ring_nf
    simp only [cos_cube_eq]
    ring
  have hcd : mkPlane (causticDeriv a r t 0) (causticDeriv a r t 1) = causticDeriv a r t := by
    apply plane_ext <;> simp
  rw [← hcd]
  exact hasDerivAt_mkPlane hq0 hq1

/-- The velocity vector `causticDeriv a r t` of the caustic is orthogonal to the normal vector
`(r sin t - a cos(2t), -(r cos t + a sin(2t)))` of the reflected ray line (tangency). -/
theorem causticDeriv_orthogonal_rayNormal (a r t : ℝ) :
    inner ℝ (causticDeriv a r t)
      (mkPlane (r * Real.sin t - a * Real.cos (2 * t))
        (-(r * Real.cos t + a * Real.sin (2 * t)))) = 0 := by
  rw [plane_inner]
  simp only [causticDeriv, mkPlane_zero, mkPlane_one]
  ring

/-- Implicit cardioid equation when the light source lies on the circumference (`a = r`,
`0 < r`, `Real.sin t ≠ -1`): shifted form centered at `(0, r / 3)`. -/
theorem cardioid_shifted_implicit {r t : ℝ} (hr : 0 < r) (ht : Real.sin t ≠ -1) :
    let F := causticPoint r r t
    ((F 0) ^ 2 + (F 1 - r / 3) ^ 2 + (2 * r / 3) * (F 1 - r / 3)) ^ 2 =
      (4 * r ^ 2 / 9) * ((F 0) ^ 2 + (F 1 - r / 3) ^ 2) := by
  intro F
  have h1s : 1 + Real.sin t ≠ 0 := by
    intro h; apply ht; linarith
  have h3s : 3 * (1 + Real.sin t) ≠ 0 := mul_ne_zero three_ne_zero h1s
  have hD : causticDenom r r t = 3 * r ^ 2 * (1 + Real.sin t) := by
    simp only [causticDenom]; ring
  have hD_ne : causticDenom r r t ≠ 0 := by
    rw [hD]; exact mul_ne_zero (mul_ne_zero three_ne_zero (pow_ne_zero 2 hr.ne')) h1s
  have hF0 : F 0 = 2 * r * Real.cos t ^ 3 / (3 * (1 + Real.sin t)) := by
    simp only [F, causticPoint, mkPlane_zero]
    rw [div_eq_div_iff hD_ne h3s, hD]
    ring
  have hF1_sub : F 1 - r / 3 = 2 * r * Real.sin t * (1 - Real.sin t) / 3 := by
    simp only [F, causticPoint, mkPlane_one]
    have h2D_ne : 2 * causticDenom r r t ≠ 0 := mul_ne_zero two_ne_zero hD_ne
    rw [div_sub_div _ _ h2D_ne three_ne_zero, div_eq_div_iff
      (mul_ne_zero h2D_ne three_ne_zero) three_ne_zero, hD, Real.sin_three_mul]
    ring
  have hsum : (F 0) ^ 2 + (F 1 - r / 3) ^ 2 = 4 * r ^ 2 * (1 - Real.sin t) ^ 2 / 9 := by
    rw [hF0, hF1_sub, div_pow, div_pow, div_add_div _ _
      (pow_ne_zero 2 h3s) (pow_ne_zero 2 three_ne_zero),
      div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 h3s) (pow_ne_zero 2 three_ne_zero))
        (by norm_num)]
    ring_nf
    simp only [cos_six_eq]
    ring
  rw [hsum, hF1_sub]
  ring

/-- Implicit cardioid equation when the light source lies on the circumference (`a = r`,
`0 < r`, `Real.sin t ≠ -1`): standard expanded form. -/
theorem cardioid_implicit {r t : ℝ} (hr : 0 < r) (ht : Real.sin t ≠ -1) :
    let F := causticPoint r r t
    ((F 0) ^ 2 + (F 1) ^ 2 - r ^ 2 / 9) ^ 2 =
      (4 * r ^ 2 / 9) * ((F 0) ^ 2 + (F 1 - r / 3) ^ 2) := by
  intro F
  have hshift := cardioid_shifted_implicit hr ht
  dsimp only at hshift ⊢
  have hid : (F 0) ^ 2 + (F 1) ^ 2 - r ^ 2 / 9 =
      (F 0) ^ 2 + (F 1 - r / 3) ^ 2 + (2 * r / 3) * (F 1 - r / 3) := by ring
  rw [hid]
  exact hshift

/-- At `t = -π / 2`, the parametric caustic meets the upper axial cusp `cuspE a r`. -/
theorem causticPoint_neg_pi_div_two {a r : ℝ} (hra : r ≠ a) (hr2a : r ≠ 2 * a) :
    causticPoint a r (-Real.pi / 2) = cuspE a r := by
  have hsin3 : Real.sin (3 * (-Real.pi / 2)) = 1 := by
    have harg : 3 * (-Real.pi / 2) = Real.pi / 2 - 2 * Real.pi := by ring
    rw [harg, Real.sin_sub_two_pi, Real.sin_pi_div_two]
  have hD : causticDenom a r (-Real.pi / 2) = (r - a) * (r - 2 * a) := by
    simp only [causticDenom, neg_div, Real.sin_neg, Real.sin_pi_div_two]; ring
  have hra' : r - a ≠ 0 := sub_ne_zero.mpr hra
  have hr2a' : r - 2 * a ≠ 0 := sub_ne_zero.mpr hr2a
  have hD_ne : causticDenom a r (-Real.pi / 2) ≠ 0 := by
    rw [hD]; exact mul_ne_zero hra' hr2a'
  apply plane_ext
  · simp [causticPoint, cuspE, neg_div]
  · simp only [causticPoint, cuspE, mkPlane_one]
    rw [div_eq_div_iff (mul_ne_zero two_ne_zero hD_ne) hr2a', hD, hsin3]
    simp only [neg_div, Real.sin_neg, Real.sin_pi_div_two]
    ring

/-- At `t = π / 2`, the parametric caustic meets the lower axial cusp `cuspD a r`. -/
theorem causticPoint_pi_div_two {a r : ℝ} (hra : r ≠ -a) (hr2a : r ≠ -2 * a) :
    causticPoint a r (Real.pi / 2) = cuspD a r := by
  have hsin3 : Real.sin (3 * (Real.pi / 2)) = -1 := by
    have harg : 3 * (Real.pi / 2) = Real.pi / 2 + Real.pi := by ring
    rw [harg, Real.sin_add_pi, Real.sin_pi_div_two]
  have hD : causticDenom a r (Real.pi / 2) = (r + a) * (r + 2 * a) := by
    simp only [causticDenom, Real.sin_pi_div_two]; ring
  have hra' : r + a ≠ 0 := by intro h; apply hra; linarith
  have hr2a' : r + 2 * a ≠ 0 := by intro h; apply hr2a; linarith
  have hD_ne : causticDenom a r (Real.pi / 2) ≠ 0 := by
    rw [hD]; exact mul_ne_zero hra' hr2a'
  apply plane_ext
  · simp [causticPoint, cuspD]
  · simp only [causticPoint, cuspD, mkPlane_one]
    rw [div_eq_div_iff (mul_ne_zero two_ne_zero hD_ne) hr2a', hD, hsin3]
    simp only [Real.sin_pi_div_two]
    ring

/-- The caustic velocity vector vanishes at the upper cusp parameter `t = -π / 2`. -/
theorem causticDeriv_neg_pi_div_two (a r : ℝ) :
    causticDeriv a r (-Real.pi / 2) = 0 := by
  apply plane_ext <;> simp [causticDeriv, neg_div]

/-- The caustic velocity vector vanishes at the lower cusp parameter `t = π / 2`. -/
theorem causticDeriv_pi_div_two (a r : ℝ) :
    causticDeriv a r (Real.pi / 2) = 0 := by
  apply plane_ext <;> simp [causticDeriv]

/-- Exact inner-product factorization `⟪E - F, D - F⟫` for `F = causticPoint a r t`. -/
theorem inner_cuspE_sub_cuspD_sub {a r t : ℝ} (hD : causticDenom a r t ≠ 0)
    (hr2a : r ≠ 2 * a) (hr_neg2a : r ≠ -2 * a) :
    let F := causticPoint a r t
    inner ℝ (cuspE a r - F) (cuspD a r - F) =
      -12 * a ^ 4 * r ^ 2 * Real.cos t ^ 2 * (a + r * Real.sin t) ^ 2 /
        ((r ^ 2 - 4 * a ^ 2) * causticDenom a r t ^ 2) := by
  intro F
  have h2D : 2 * causticDenom a r t ≠ 0 := mul_ne_zero two_ne_zero hD
  have hsub : r - 2 * a ≠ 0 := sub_ne_zero.mpr hr2a
  have hadd : r + 2 * a ≠ 0 := by intro h; apply hr_neg2a; linarith
  have hsq : r ^ 2 - 4 * a ^ 2 ≠ 0 := by
    have hfac : r ^ 2 - 4 * a ^ 2 = (r - 2 * a) * (r + 2 * a) := by ring
    rw [hfac]; exact mul_ne_zero hsub hadd
  set D := causticDenom a r t
  set Nx := 2 * a ^ 2 * r * Real.cos t ^ 3
  set Ny := a * r * (2 * r + 3 * a * Real.sin t + a * Real.sin (3 * t))
  have h0 : (cuspE a r - F) 0 * (cuspD a r - F) 0 = Nx ^ 2 / D ^ 2 := by
    simp only [F, PiLp.sub_apply, cuspE, cuspD, causticPoint, mkPlane_zero, Nx, D]
    ring
  have h1E : (cuspE a r - F) 1 =
      (a * r * (2 * D) - (r - 2 * a) * Ny) / ((r - 2 * a) * (2 * D)) := by
    simp only [F, PiLp.sub_apply, cuspE, causticPoint, mkPlane_one, Ny, D]
    exact div_sub_div _ _ hsub h2D
  have h1D : (cuspD a r - F) 1 =
      (a * r * (2 * D) - (r + 2 * a) * Ny) / ((r + 2 * a) * (2 * D)) := by
    simp only [F, PiLp.sub_apply, cuspD, causticPoint, mkPlane_one, Ny, D]
    exact div_sub_div _ _ hadd h2D
  have hden1 : ((r - 2 * a) * (2 * D)) * ((r + 2 * a) * (2 * D)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hsub h2D) (mul_ne_zero hadd h2D)
  rw [plane_inner, h0, h1E, h1D, div_mul_div_comm,
    div_add_div _ _ (pow_ne_zero 2 hD) hden1,
    div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hD) hden1)
      (mul_ne_zero hsq (pow_ne_zero 2 hD))]
  simp only [Nx, Ny, D, causticDenom, Real.sin_three_mul]
  ring_nf
  simp only [cos_six_eq, cos_sq_eq]
  ring

/-- Geometric characterization of a horizontal incident ray: `sin t = -a / r` holds if and only
if the incident vector `B(t) - C` is orthogonal to the vertical axis `A - C`. -/
theorem sin_eq_neg_div_iff_incident_orthogonal_axis {a r t : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Real.sin t = -a / r ↔ inner ℝ (circlePoint r t - sourceC a) (centerA - sourceC a) = 0 := by
  rw [plane_inner]
  simp only [PiLp.sub_apply, circlePoint, sourceC, centerA, mkPlane_zero, mkPlane_one]
  have ha' : a ≠ 0 := ha.ne'
  have hr' : r ≠ 0 := hr.ne'
  constructor
  · intro ht
    rw [ht, mul_div_cancel₀ _ hr']
    ring
  · intro hperp
    rw [eq_div_iff hr']
    have hlin : (r * Real.sin t + a) * a = 0 := by linear_combination hperp
    have h0 : r * Real.sin t + a = 0 := (mul_eq_zero.mp hlin).resolve_right ha'
    linarith

/-- Right-angle property (`fig3.png`): for an interior light source `0 < a < r` (`r ≠ 2a`,
`cos t ≠ 0`), `∠ E F D = π / 2` if and only if `sin t = -a / r`. -/
theorem angle_cuspE_causticPoint_cuspD_eq_pi_div_two_iff {a r t : ℝ}
    (ha : 0 < a) (har : a < r) (hr2a : r ≠ 2 * a) (hcos : Real.cos t ≠ 0) :
    ∠ (cuspE a r) (causticPoint a r t) (cuspD a r) = Real.pi / 2 ↔ Real.sin t = -a / r := by
  have hr : 0 < r := lt_trans ha har
  have hr' : r ≠ 0 := hr.ne'
  have hr_neg2a : r ≠ -2 * a := by linarith
  have hsub : r - 2 * a ≠ 0 := sub_ne_zero.mpr hr2a
  have hadd : r + 2 * a ≠ 0 := by linarith
  have hsq : r ^ 2 - 4 * a ^ 2 ≠ 0 := by
    have hfac : r ^ 2 - 4 * a ^ 2 = (r - 2 * a) * (r + 2 * a) := by ring
    rw [hfac]; exact mul_ne_zero hsub hadd
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
    vsub_eq_sub, vsub_eq_sub]
  by_cases hD : causticDenom a r t = 0
  · have hF0 : causticPoint a r t = 0 := by
      apply plane_ext <;> simp [causticPoint, hD]
    rw [hF0, sub_zero, sub_zero, plane_inner]
    simp only [cuspE, cuspD, mkPlane_zero, mkPlane_one]
    constructor
    · intro h0
      exfalso
      have hprod : (a * r / (r - 2 * a)) * (a * r / (r + 2 * a)) = 0 := by linarith
      rcases mul_eq_zero.mp hprod with h1 | h2
      · exact div_ne_zero (mul_ne_zero ha.ne' hr') hsub h1
      · exact div_ne_zero (mul_ne_zero ha.ne' hr') hadd h2
    · intro hsin
      exfalso
      have hD' : 2 * a ^ 2 + r ^ 2 + 3 * a * r * (-a / r) = 0 := by
        simpa [causticDenom, hsin] using hD
      have hmul : (2 * a ^ 2 + r ^ 2 + 3 * a * r * (-a / r)) * r = 0 := by
        rw [hD', zero_mul]
      have hdiff : r * (r ^ 2 - a ^ 2) = 0 := by
        have hcancel : 3 * a * r * (-a / r) * r = -3 * a ^ 2 * r := by
          calc 3 * a * r * (-a / r) * r = 3 * a * r * ((-a / r) * r) := by ring
            _ = 3 * a * r * (-a) := by rw [div_mul_cancel₀ _ hr']
            _ = -3 * a ^ 2 * r := by ring
        linear_combination hmul - hcancel
      have ha2 : a ^ 2 < r ^ 2 := by nlinarith
      have hpos : 0 < r * (r ^ 2 - a ^ 2) := mul_pos hr (sub_pos.mpr ha2)
      linarith
  · rw [inner_cuspE_sub_cuspD_sub hD hr2a hr_neg2a]
    have hden_ne : (r ^ 2 - 4 * a ^ 2) * causticDenom a r t ^ 2 ≠ 0 :=
      mul_ne_zero hsq (pow_ne_zero 2 hD)
    have hpre_ne : -12 * a ^ 4 * r ^ 2 * Real.cos t ^ 2 ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero 4 ha.ne'))
        (pow_ne_zero 2 hr')) (pow_ne_zero 2 hcos)
      norm_num
    rw [div_eq_zero_iff]
    simp only [hden_ne, or_false, mul_eq_zero, hpre_ne, false_or, sq_eq_zero_iff]
    constructor
    · intro h0
      rw [eq_div_iff hr']
      linarith
    · intro hsin
      rw [eq_div_iff hr'] at hsin
      linarith

/-- Intended-domain witness (`r = 3`, `a = 1`, `t = arcsin (-1 / 3)`): verifies non-vacuity of
all geometric hypotheses and the exact right-angle conclusion `∠ E F D = π / 2`. -/
theorem rightAngle_witness :
    let a : ℝ := 1
    let r : ℝ := 3
    let t : ℝ := Real.arcsin (-1 / 3)
    0 < a ∧ a < r ∧ r ≠ 2 * a ∧ Real.cos t ≠ 0 ∧
      ∠ (cuspE a r) (causticPoint a r t) (cuspD a r) = Real.pi / 2 := by
  intro a r t
  have ha : (0 : ℝ) < 1 := by norm_num
  have har : (1 : ℝ) < 3 := by norm_num
  have hr2a : (3 : ℝ) ≠ 2 * 1 := by norm_num
  have hsin : Real.sin t = -1 / 3 := Real.sin_arcsin (by norm_num) (by norm_num)
  have hcos : Real.cos t ≠ 0 := by
    intro h0
    have htrig := Real.cos_sq_add_sin_sq t
    rw [h0, hsin] at htrig
    norm_num at htrig
  refine ⟨ha, har, hr2a, hcos, ?_⟩
  rw [angle_cuspE_causticPoint_cuspD_eq_pi_div_two_iff ha har hr2a hcos]
  simpa [a, r] using hsin

end Papers.arxiv_2401_13701.CoffeeCupCaustic
