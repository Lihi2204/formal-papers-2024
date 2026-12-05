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
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Box Solar Cooker

Formalization of Section 3.3 ("Box Solar Cooker") and Figure 2 of Philip Todd and Danny Aley,
*Using GXWeb for Theorem Proving and Mathematical Modelling* (`arXiv:2401.13701v1`, EPTCS 398,
2024).

## Mathematical Summary

In the Euclidean plane `Plane := EuclideanSpace ℝ (Fin 2)`:
* The box base lies horizontally from the hinge `hingeB = (0, 0)` to `baseEdgeA L = (L, 0)` with
  `L > 0`.
* The reflective lid of equal length `L` opens at angle `θ` above the positive horizontal axis,
  extending from `hingeB` to `lidEdgeC L θ = (L cos θ, L sin θ)`.
* Parallel sunlight arrives at elevation angle `φ` (`0 < φ < θ`) with incoming direction
  `incidentDir φ = (-cos φ, -sin φ)`.
* Reflecting across the lid segment `BC` produces the reflected direction
  `reflectedDir θ φ = (-cos (2 * θ - φ), -sin (2 * θ - φ))`, satisfying the law of reflection
  at `C` with angle `θ - φ` between the reflected ray and the lid `CB`.
* For `2 * θ - φ < π`, the reflected ray from `C` meets the base line at
  `reflectedBasePoint L θ φ = (L sin (θ - φ) / sin (2 * θ - φ), 0)` (`D` in Figure 2), yielding
  the two symbolic angle formulas displayed in Figure 2:
  * `∠ D C B = θ - φ` (`180`-degree measure: `θ° - φ°`),
  * `∠ B D C = π - 2 * θ + φ` (`180`-degree measure: `180 - 2 * θ° + φ°`).
* Equating the two base angles of `△CBD` (equivalently `D = A`) gives the optimal lid opening
  angle `θ = (π + 2 * φ) / 3` (`θ° = (180 + 2 * φ°) / 3`). For `φ < θ < (π + 2 * φ) / 3` the
  reflected ray lands strictly inside the box (`0 < D.x < L`), whereas for
  `(π + 2 * φ) / 3 < θ` with `2 * θ - φ < π` it overshoots `A` (`D.x > L`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2401_13701.BoxSolarCooker

open scoped EuclideanGeometry RealInnerProductSpace

/-- The two-dimensional Euclidean plane `ℝ²`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Construct a point in `Plane` from Cartesian coordinates `(x, y)`. -/
@[expose] noncomputable def mkPlane (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

theorem mkPlane_def : mkPlane = fun x y ↦ WithLp.toLp 2 ![x, y] := rfl

@[simp]
theorem mkPlane_zero (x y : ℝ) : mkPlane x y 0 = x := rfl

@[simp]
theorem mkPlane_one (x y : ℝ) : mkPlane x y 1 = y := rfl

/-- Conversion from radians to degrees (`x ↦ x * (180 / π)`). -/
@[expose] noncomputable def radToDeg (x : ℝ) : ℝ := x * (180 / Real.pi)

theorem radToDeg_def : radToDeg = fun x ↦ x * (180 / Real.pi) := rfl

@[simp]
theorem radToDeg_apply (x : ℝ) : radToDeg x = x * (180 / Real.pi) := rfl

theorem radToDeg_add (x y : ℝ) : radToDeg (x + y) = radToDeg x + radToDeg y := by
  simp only [radToDeg_apply, add_mul]

theorem radToDeg_sub (x y : ℝ) : radToDeg (x - y) = radToDeg x - radToDeg y := by
  simp only [radToDeg_apply, sub_mul]

theorem radToDeg_pi : radToDeg Real.pi = 180 := by
  simp only [radToDeg_apply]
  exact mul_div_cancel₀ 180 Real.pi_ne_zero

theorem radToDeg_inj {x y : ℝ} (h : radToDeg x = radToDeg y) : x = y := by
  have hpos : (0 : ℝ) < 180 / Real.pi := div_pos (by norm_num) Real.pi_pos
  exact mul_right_cancel₀ (ne_of_gt hpos) h

/-- The hinge vertex `B = (0, 0)` between the box base and the reflective lid. -/
@[expose] noncomputable def hingeB : Plane := mkPlane 0 0

theorem hingeB_def : hingeB = mkPlane 0 0 := rfl

@[simp]
theorem hingeB_zero : hingeB 0 = 0 := rfl

@[simp]
theorem hingeB_one : hingeB 1 = 0 := rfl

/-- The outer edge `A = (L, 0)` of the horizontal box base of length `L`. -/
@[expose] noncomputable def baseEdgeA (L : ℝ) : Plane := mkPlane L 0

theorem baseEdgeA_def : baseEdgeA = fun L ↦ mkPlane L 0 := rfl

@[simp]
theorem baseEdgeA_zero (L : ℝ) : baseEdgeA L 0 = L := rfl

@[simp]
theorem baseEdgeA_one (L : ℝ) : baseEdgeA L 1 = 0 := rfl

/-- The outer edge `C = (L cos θ, L sin θ)` of the reflective lid of length `L` opened at angle `θ`
above the positive horizontal axis. -/
@[expose] noncomputable def lidEdgeC (L θ : ℝ) : Plane :=
  mkPlane (L * Real.cos θ) (L * Real.sin θ)

theorem lidEdgeC_def : lidEdgeC = fun L θ ↦ mkPlane (L * Real.cos θ) (L * Real.sin θ) := rfl

@[simp]
theorem lidEdgeC_zero (L θ : ℝ) : lidEdgeC L θ 0 = L * Real.cos θ := rfl

@[simp]
theorem lidEdgeC_one (L θ : ℝ) : lidEdgeC L θ 1 = L * Real.sin θ := rfl

/-- The unit propagation vector `(-cos φ, -sin φ)` of an incoming solar ray at elevation angle `φ`
above the positive horizontal axis. -/
@[expose] noncomputable def incidentDir (φ : ℝ) : Plane := mkPlane (-Real.cos φ) (-Real.sin φ)

theorem incidentDir_def : incidentDir = fun φ ↦ mkPlane (-Real.cos φ) (-Real.sin φ) := rfl

@[simp]
theorem incidentDir_zero (φ : ℝ) : incidentDir φ 0 = -Real.cos φ := rfl

@[simp]
theorem incidentDir_one (φ : ℝ) : incidentDir φ 1 = -Real.sin φ := rfl

/-- A point one unit upstream of `lidEdgeC L θ` along the incoming solar ray. -/
@[expose] noncomputable def incidentSource (L θ φ : ℝ) : Plane := lidEdgeC L θ - incidentDir φ

theorem incidentSource_def :
    incidentSource = fun L θ φ ↦ lidEdgeC L θ - incidentDir φ := rfl

@[simp]
theorem incidentSource_apply (L θ φ : ℝ) :
    incidentSource L θ φ = lidEdgeC L θ - incidentDir φ := rfl

/-- A point one unit downstream of `lidEdgeC L θ` along the unreflected continuation of the
incoming solar ray. -/
@[expose] noncomputable def incidentContinuation (L θ φ : ℝ) : Plane :=
  lidEdgeC L θ + incidentDir φ

theorem incidentContinuation_def :
    incidentContinuation = fun L θ φ ↦ lidEdgeC L θ + incidentDir φ := rfl

@[simp]
theorem incidentContinuation_apply (L θ φ : ℝ) :
    incidentContinuation L θ φ = lidEdgeC L θ + incidentDir φ := rfl

/-- The unit tangent vector `(cos θ, sin θ)` along the lid from `B` to `C`. -/
@[expose] noncomputable def lidDir (θ : ℝ) : Plane := mkPlane (Real.cos θ) (Real.sin θ)

theorem lidDir_def : lidDir = fun θ ↦ mkPlane (Real.cos θ) (Real.sin θ) := rfl

@[simp]
theorem lidDir_zero (θ : ℝ) : lidDir θ 0 = Real.cos θ := rfl

@[simp]
theorem lidDir_one (θ : ℝ) : lidDir θ 1 = Real.sin θ := rfl

/-- The unit normal vector `(-sin θ, cos θ)` perpendicular to the lid segment `BC`. -/
@[expose] noncomputable def lidNormal (θ : ℝ) : Plane := mkPlane (-Real.sin θ) (Real.cos θ)

theorem lidNormal_def : lidNormal = fun θ ↦ mkPlane (-Real.sin θ) (Real.cos θ) := rfl

@[simp]
theorem lidNormal_zero (θ : ℝ) : lidNormal θ 0 = -Real.sin θ := rfl

@[simp]
theorem lidNormal_one (θ : ℝ) : lidNormal θ 1 = Real.cos θ := rfl

/-- The unit direction vector obtained by reflecting `incidentDir φ` across the lid line spanned
by `lidDir θ` (reversing the normal component along `lidNormal θ`). -/
@[expose] noncomputable def reflectedDir (θ φ : ℝ) : Plane :=
  incidentDir φ - (2 * inner ℝ (incidentDir φ) (lidNormal θ)) • lidNormal θ

theorem reflectedDir_def :
    reflectedDir = fun θ φ ↦
      incidentDir φ - (2 * inner ℝ (incidentDir φ) (lidNormal θ)) • lidNormal θ := rfl

/-- The intersection point `D = (L sin (θ - φ) / sin (2 * θ - φ), 0)` of the reflected ray from
`lidEdgeC L θ` with the horizontal base line through `hingeB` and `baseEdgeA L`. -/
@[expose] noncomputable def reflectedBasePoint (L θ φ : ℝ) : Plane :=
  mkPlane (L * Real.sin (θ - φ) / Real.sin (2 * θ - φ)) 0

theorem reflectedBasePoint_def :
    reflectedBasePoint = fun L θ φ ↦
      mkPlane (L * Real.sin (θ - φ) / Real.sin (2 * θ - φ)) 0 := rfl

@[simp]
theorem reflectedBasePoint_zero (L θ φ : ℝ) :
    reflectedBasePoint L θ φ 0 = L * Real.sin (θ - φ) / Real.sin (2 * θ - φ) := rfl

@[simp]
theorem reflectedBasePoint_one (L θ φ : ℝ) :
    reflectedBasePoint L θ φ 1 = 0 := rfl

private theorem plane_ext {u v : Plane} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  apply PiLp.ext
  intro i
  fin_cases i
  · exact h0
  · exact h1

private theorem inner_plane (u v : Plane) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private theorem norm_sq_plane (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp

private theorem norm_eq_one_of_sq_add_sq {u : Plane} (h : u 0 ^ 2 + u 1 ^ 2 = 1) : ‖u‖ = 1 := by
  have hsq : ‖u‖ ^ 2 = 1 ^ 2 := by
    rw [norm_sq_plane, h]
    norm_num
  nlinarith [norm_nonneg u]

private theorem norm_lidDir (θ : ℝ) : ‖lidDir θ‖ = 1 := by
  apply norm_eq_one_of_sq_add_sq
  simp [Real.cos_sq_add_sin_sq]

private theorem norm_lidNormal (θ : ℝ) : ‖lidNormal θ‖ = 1 := by
  apply norm_eq_one_of_sq_add_sq
  simp [Real.sin_sq_add_cos_sq]

private theorem norm_incidentDir (φ : ℝ) : ‖incidentDir φ‖ = 1 := by
  apply norm_eq_one_of_sq_add_sq
  simp [Real.cos_sq_add_sin_sq]

private theorem inner_lidDir_lidNormal (θ : ℝ) : inner ℝ (lidDir θ) (lidNormal θ) = 0 := by
  rw [inner_plane]
  simp only [lidDir_zero, lidDir_one, lidNormal_zero, lidNormal_one]
  ring

/-- The base segment `BA` has length `L` for `L > 0`. -/
theorem dist_hingeB_baseEdgeA {L : ℝ} (hL : 0 < L) : dist hingeB (baseEdgeA L) = L := by
  rw [dist_eq_norm]
  have hsq : ‖hingeB - baseEdgeA L‖ ^ 2 = L ^ 2 := by
    rw [norm_sq_plane]
    simp
  nlinarith [norm_nonneg (hingeB - baseEdgeA L)]

/-- The lid segment `BC` has length `L` for `L > 0`. -/
theorem dist_hingeB_lidEdgeC {L : ℝ} (hL : 0 < L) (θ : ℝ) : dist hingeB (lidEdgeC L θ) = L := by
  rw [dist_eq_norm]
  have hsq : ‖hingeB - lidEdgeC L θ‖ ^ 2 = L ^ 2 := by
    rw [norm_sq_plane]
    simp only [PiLp.sub_apply, hingeB_zero, hingeB_one, lidEdgeC_zero, lidEdgeC_one, zero_sub,
      even_two, Even.neg_pow]
    calc
      (L * Real.cos θ) ^ 2 + (L * Real.sin θ) ^ 2
          = L ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = L ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  nlinarith [norm_nonneg (hingeB - lidEdgeC L θ)]

/-- Displacement from the hinge `B` to the lid tip `C` along `lidDir θ`. -/
theorem lidEdgeC_sub_hingeB (L θ : ℝ) : lidEdgeC L θ - hingeB = L • lidDir θ := by
  apply plane_ext <;> simp

/-- Displacement from the lid tip `C` to the hinge `B` along `-lidDir θ`. -/
theorem hingeB_sub_lidEdgeC (L θ : ℝ) : hingeB - lidEdgeC L θ = L • (-lidDir θ) := by
  apply plane_ext <;> simp

/-- The opening angle `∠ C B A` at the hinge equals `θ` for `0 < L` and `0 < θ < π`. -/
theorem angle_lid_base {L : ℝ} (hL : 0 < L) {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    ∠ (lidEdgeC L θ) hingeB (baseEdgeA L) = θ := by
  have hCB : lidEdgeC L θ -ᵥ hingeB = L • lidDir θ := lidEdgeC_sub_hingeB L θ
  have hAB : baseEdgeA L -ᵥ hingeB = L • mkPlane 1 0 := by
    apply plane_ext <;> simp
  rw [EuclideanGeometry.angle, hCB, hAB,
    InnerProductGeometry.angle_smul_left_of_pos _ _ hL,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hL,
    InnerProductGeometry.angle]
  have h1 : ‖mkPlane 1 0‖ = 1 := norm_eq_one_of_sq_add_sq (by simp)
  have hinner : inner ℝ (lidDir θ) (mkPlane 1 0) = Real.cos θ := by
    rw [inner_plane]
    simp
  rw [norm_lidDir, h1, mul_one, div_one, hinner]
  exact Real.arccos_cos (le_of_lt hθ0) (le_of_lt hθpi)

/-- Normal component of the incident ray relative to the lid:
`⟪incidentDir φ, lidNormal θ⟫ = sin (θ - φ)`. -/
theorem inner_incidentDir_lidNormal (θ φ : ℝ) :
    inner ℝ (incidentDir φ) (lidNormal θ) = Real.sin (θ - φ) := by
  rw [inner_plane, Real.sin_sub]
  simp only [incidentDir_zero, incidentDir_one, lidNormal_zero, lidNormal_one]
  ring

/-- Tangential component of the incident ray relative to the lid:
`⟪incidentDir φ, lidDir θ⟫ = -cos (θ - φ)`. -/
theorem inner_incidentDir_lidDir (θ φ : ℝ) :
    inner ℝ (incidentDir φ) (lidDir θ) = -Real.cos (θ - φ) := by
  rw [inner_plane, Real.cos_sub]
  simp only [incidentDir_zero, incidentDir_one, lidDir_zero, lidDir_one]
  ring

/-- Explicit coordinate formula for the reflected ray direction:
`reflectedDir θ φ = mkPlane (-cos (2 * θ - φ)) (-sin (2 * θ - φ))`. -/
theorem reflectedDir_eq_mkPlane (θ φ : ℝ) :
    reflectedDir θ φ = mkPlane (-Real.cos (2 * θ - φ)) (-Real.sin (2 * θ - φ)) := by
  have hcos : Real.cos (2 * θ - φ) =
      Real.cos θ * Real.cos (θ - φ) - Real.sin θ * Real.sin (θ - φ) := by
    have : 2 * θ - φ = θ + (θ - φ) := by ring
    rw [this, Real.cos_add]
  have hsin : Real.sin (2 * θ - φ) =
      Real.sin θ * Real.cos (θ - φ) + Real.cos θ * Real.sin (θ - φ) := by
    have : 2 * θ - φ = θ + (θ - φ) := by ring
    rw [this, Real.sin_add]
  apply plane_ext
  · simp only [reflectedDir, inner_incidentDir_lidNormal, PiLp.sub_apply, PiLp.smul_apply,
      incidentDir_zero, lidNormal_zero, mkPlane_zero, smul_eq_mul]
    rw [hcos, Real.cos_sub, Real.sin_sub]
    linear_combination Real.cos φ * Real.cos_sq_add_sin_sq θ
  · simp only [reflectedDir, inner_incidentDir_lidNormal, PiLp.sub_apply, PiLp.smul_apply,
      incidentDir_one, lidNormal_one, mkPlane_one, smul_eq_mul]
    rw [hsin, Real.cos_sub, Real.sin_sub]
    linear_combination Real.sin φ * Real.cos_sq_add_sin_sq θ

@[simp]
theorem reflectedDir_zero (θ φ : ℝ) : reflectedDir θ φ 0 = -Real.cos (2 * θ - φ) := by
  rw [reflectedDir_eq_mkPlane, mkPlane_zero]

@[simp]
theorem reflectedDir_one (θ φ : ℝ) : reflectedDir θ φ 1 = -Real.sin (2 * θ - φ) := by
  rw [reflectedDir_eq_mkPlane, mkPlane_one]

/-- The reflected direction is a unit vector. -/
theorem norm_reflectedDir (θ φ : ℝ) : ‖reflectedDir θ φ‖ = 1 := by
  apply norm_eq_one_of_sq_add_sq
  simp [Real.cos_sq_add_sin_sq]

/-- Reflection preserves the tangential component along `lidDir θ` and negates the normal
component along `lidNormal θ`. -/
theorem reflectedDir_decompose (θ φ : ℝ) :
    reflectedDir θ φ =
      inner ℝ (incidentDir φ) (lidDir θ) • lidDir θ -
        inner ℝ (incidentDir φ) (lidNormal θ) • lidNormal θ := by
  rw [inner_incidentDir_lidDir, inner_incidentDir_lidNormal]
  have hcos : Real.cos (2 * θ - φ) =
      Real.cos θ * Real.cos (θ - φ) - Real.sin θ * Real.sin (θ - φ) := by
    have : 2 * θ - φ = θ + (θ - φ) := by ring
    rw [this, Real.cos_add]
  have hsin : Real.sin (2 * θ - φ) =
      Real.sin θ * Real.cos (θ - φ) + Real.cos θ * Real.sin (θ - φ) := by
    have : 2 * θ - φ = θ + (θ - φ) := by ring
    rw [this, Real.sin_add]
  apply plane_ext
  · simp only [reflectedDir_zero, PiLp.sub_apply, PiLp.smul_apply, lidDir_zero, lidNormal_zero,
      smul_eq_mul]
    rw [hcos]
    ring
  · simp only [reflectedDir_one, PiLp.sub_apply, PiLp.smul_apply, lidDir_one, lidNormal_one,
      smul_eq_mul]
    rw [hsin]
    ring

private theorem bounds_theta_sub_phi {θ φ : ℝ} (hφ : 0 < φ) (hφθ : φ < θ) (hθpi : θ < Real.pi) :
    0 ≤ θ - φ ∧ θ - φ ≤ Real.pi := by
  constructor <;> linarith

/-- The unreflected continuation of the incident ray at `C` makes angle `θ - φ` with the lid
segment `CB`. -/
theorem angle_incidentContinuation_lid_eq {L : ℝ} (hL : 0 < L) {θ φ : ℝ}
    (hφ : 0 < φ) (hφθ : φ < θ) (hθpi : θ < Real.pi) :
    ∠ (incidentContinuation L θ φ) (lidEdgeC L θ) hingeB = θ - φ := by
  have h1 : incidentContinuation L θ φ -ᵥ lidEdgeC L θ = incidentDir φ := by
    simp [incidentContinuation]
  have h2 : hingeB -ᵥ lidEdgeC L θ = L • (-lidDir θ) := hingeB_sub_lidEdgeC L θ
  rw [EuclideanGeometry.angle, h1, h2,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hL,
    InnerProductGeometry.angle]
  have hnorm : ‖-lidDir θ‖ = 1 := by rw [norm_neg, norm_lidDir]
  have hinner : inner ℝ (incidentDir φ) (-lidDir θ) = Real.cos (θ - φ) := by
    rw [inner_neg_right, inner_incidentDir_lidDir, neg_neg]
  rw [norm_incidentDir, hnorm, mul_one, div_one, hinner]
  have hb := bounds_theta_sub_phi hφ hφθ hθpi
  exact Real.arccos_cos hb.1 hb.2

/-- The reflected ray at `C` makes angle `θ - φ` with the lid segment `CB`. -/
theorem angle_reflectedDir_lid_eq {L : ℝ} (hL : 0 < L) {θ φ : ℝ}
    (hφ : 0 < φ) (hφθ : φ < θ) (hθpi : θ < Real.pi) :
    ∠ (lidEdgeC L θ + reflectedDir θ φ) (lidEdgeC L θ) hingeB = θ - φ := by
  have h1 : (lidEdgeC L θ + reflectedDir θ φ) -ᵥ lidEdgeC L θ = reflectedDir θ φ := by simp
  have h2 : hingeB -ᵥ lidEdgeC L θ = L • (-lidDir θ) := hingeB_sub_lidEdgeC L θ
  rw [EuclideanGeometry.angle, h1, h2,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hL,
    InnerProductGeometry.angle]
  have hnorm : ‖-lidDir θ‖ = 1 := by rw [norm_neg, norm_lidDir]
  have hinner : inner ℝ (reflectedDir θ φ) (-lidDir θ) = Real.cos (θ - φ) := by
    rw [inner_plane]
    have : (2 * θ - φ) - θ = θ - φ := by ring
    simp only [reflectedDir_zero, reflectedDir_one, PiLp.neg_apply, lidDir_zero, lidDir_one]
    calc
      -Real.cos (2 * θ - φ) * -Real.cos θ + -Real.sin (2 * θ - φ) * -Real.sin θ
          = Real.cos (2 * θ - φ) * Real.cos θ + Real.sin (2 * θ - φ) * Real.sin θ := by ring
      _ = Real.cos ((2 * θ - φ) - θ) := (Real.cos_sub _ _).symm
      _ = Real.cos (θ - φ) := by rw [this]
  rw [norm_reflectedDir, hnorm, mul_one, div_one, hinner]
  have hb := bounds_theta_sub_phi hφ hφθ hθpi
  exact Real.arccos_cos hb.1 hb.2

/-- Law of reflection at `C` relative to the lid segment `CB`: the angle between the unreflected
incident ray and `CB` equals the angle between the reflected ray and `CB`. -/
theorem law_of_reflection_lid_angle {L : ℝ} (hL : 0 < L) {θ φ : ℝ}
    (hφ : 0 < φ) (hφθ : φ < θ) (hθpi : θ < Real.pi) :
    ∠ (incidentContinuation L θ φ) (lidEdgeC L θ) hingeB =
      ∠ (lidEdgeC L θ + reflectedDir θ φ) (lidEdgeC L θ) hingeB := by
  rw [angle_incidentContinuation_lid_eq hL hφ hφθ hθpi,
    angle_reflectedDir_lid_eq hL hφ hφθ hθpi]

/-- The upstream incoming ray segment from `incidentSource L θ φ` to `C` makes supplementary
angle `π - (θ - φ)` with the lid segment `CB`. -/
theorem angle_incidentSource_lid_eq {L : ℝ} (hL : 0 < L) {θ φ : ℝ}
    (hφ : 0 < φ) (hφθ : φ < θ) (hθpi : θ < Real.pi) :
    ∠ (incidentSource L θ φ) (lidEdgeC L θ) hingeB = Real.pi - (θ - φ) := by
  have h1 : incidentSource L θ φ -ᵥ lidEdgeC L θ = -incidentDir φ := by
    simp [incidentSource]
  have h2 : hingeB -ᵥ lidEdgeC L θ = L • (-lidDir θ) := hingeB_sub_lidEdgeC L θ
  rw [EuclideanGeometry.angle, h1, h2,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hL,
    InnerProductGeometry.angle_neg_left]
  have hcont : InnerProductGeometry.angle (incidentDir φ) (-lidDir θ) = θ - φ := by
    have hc := angle_incidentContinuation_lid_eq hL hφ hφθ hθpi
    have h1' : incidentContinuation L θ φ -ᵥ lidEdgeC L θ = incidentDir φ := by
      simp [incidentContinuation]
    rw [EuclideanGeometry.angle, h1', h2,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hL] at hc
    exact hc
  rw [hcont]

/-- Law of reflection at `C` relative to the front-facing lid normal `-lidNormal θ`: the angle of
incidence equals the angle of reflection (`π / 2 - (θ - φ)`). -/
theorem law_of_reflection_normal_angle (L : ℝ) {θ φ : ℝ}
    (hφθ : φ < θ) (hθ2 : θ - φ < Real.pi / 2) :
    ∠ (incidentSource L θ φ) (lidEdgeC L θ) (lidEdgeC L θ - lidNormal θ) =
      ∠ (lidEdgeC L θ + reflectedDir θ φ) (lidEdgeC L θ) (lidEdgeC L θ - lidNormal θ) := by
  have hb0 : 0 ≤ Real.pi / 2 - (θ - φ) := by linarith
  have hbpi : Real.pi / 2 - (θ - φ) ≤ Real.pi := by linarith [Real.pi_pos]
  have h2 : (lidEdgeC L θ - lidNormal θ) -ᵥ lidEdgeC L θ = -lidNormal θ := by
    simp [vsub_eq_sub]
  have hinc :
      ∠ (incidentSource L θ φ) (lidEdgeC L θ) (lidEdgeC L θ - lidNormal θ) =
        Real.pi / 2 - (θ - φ) := by
    have h1 : incidentSource L θ φ -ᵥ lidEdgeC L θ = -incidentDir φ := by
      simp [incidentSource]
    rw [EuclideanGeometry.angle, h1, h2, InnerProductGeometry.angle, norm_neg,
      norm_incidentDir, norm_neg, norm_lidNormal, mul_one, div_one, inner_neg_neg,
      inner_incidentDir_lidNormal, ← Real.cos_pi_div_two_sub]
    exact Real.arccos_cos hb0 hbpi
  have href :
      ∠ (lidEdgeC L θ + reflectedDir θ φ) (lidEdgeC L θ) (lidEdgeC L θ - lidNormal θ) =
        Real.pi / 2 - (θ - φ) := by
    have h1 : (lidEdgeC L θ + reflectedDir θ φ) -ᵥ lidEdgeC L θ = reflectedDir θ φ := by simp
    rw [EuclideanGeometry.angle, h1, h2, InnerProductGeometry.angle,
      norm_reflectedDir, norm_neg, norm_lidNormal, mul_one, div_one, inner_neg_right]
    have hinner : inner ℝ (reflectedDir θ φ) (lidNormal θ) = -Real.sin (θ - φ) := by
      rw [reflectedDir_decompose, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        inner_lidDir_lidNormal, real_inner_self_eq_norm_sq, norm_lidNormal,
        inner_incidentDir_lidNormal]
      ring
    rw [hinner, neg_neg, ← Real.cos_pi_div_two_sub]
    exact Real.arccos_cos hb0 hbpi
  rw [hinc, href]

private theorem theta_lt_pi_of_bounds {θ φ : ℝ} (hφθ : φ < θ) (h2θφ : 2 * θ - φ < Real.pi) :
    θ < Real.pi := by linarith

private theorem sin_two_theta_sub_phi_pos {θ φ : ℝ}
    (hφ : 0 < φ) (hφθ : φ < θ) (h2θφ : 2 * θ - φ < Real.pi) :
    0 < Real.sin (2 * θ - φ) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith) h2θφ

private theorem sin_theta_sub_phi_pos {θ φ : ℝ}
    (hφ : 0 < φ) (hφθ : φ < θ) (h2θφ : 2 * θ - φ < Real.pi) :
    0 < Real.sin (θ - φ) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

/-- `reflectedBasePoint L θ φ` lies strictly forward along the reflected ray from `lidEdgeC L θ`,
with positive ray parameter `s = L sin θ / sin (2 * θ - φ) > 0`. -/
theorem reflectedBasePoint_on_reflected_ray {L θ φ : ℝ}
    (hL : 0 < L) (hφ : 0 < φ) (hφθ : φ < θ) (h2θφ : 2 * θ - φ < Real.pi) :
    ∃ s : ℝ, 0 < s ∧ reflectedBasePoint L θ φ = lidEdgeC L θ + s • reflectedDir θ φ := by
  have hθpi : θ < Real.pi := theta_lt_pi_of_bounds hφθ h2θφ
  have hθ0 : 0 < θ := lt_trans hφ hφθ
  have hsinθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  have hsin2 : 0 < Real.sin (2 * θ - φ) := sin_two_theta_sub_phi_pos hφ hφθ h2θφ
  refine ⟨L * Real.sin θ / Real.sin (2 * θ - φ), div_pos (mul_pos hL hsinθ) hsin2, ?_⟩
  apply plane_ext
  · simp only [reflectedBasePoint_zero, PiLp.add_apply, PiLp.smul_apply, lidEdgeC_zero,
      reflectedDir_zero, smul_eq_mul]
    have hsin_sub :
        Real.sin (θ - φ) =
          Real.sin (2 * θ - φ) * Real.cos θ - Real.cos (2 * θ - φ) * Real.sin θ := by
      have : θ - φ = (2 * θ - φ) - θ := by ring
      rw [this, Real.sin_sub]
    rw [hsin_sub]
    field_simp [ne_of_gt hsin2]
    ring
  · simp only [reflectedBasePoint_one, PiLp.add_apply, PiLp.smul_apply, lidEdgeC_one,
      reflectedDir_one, smul_eq_mul]
    field_simp [ne_of_gt hsin2]
    ring

/-- Figure 2 symbolic formula 1: the angle `∠ D C B` between the reflected ray to `D` and the
lid `CB` equals `θ - φ`. -/
theorem angle_reflectedBasePoint_lid_hingeB {L θ φ : ℝ}
    (hL : 0 < L) (hφ : 0 < φ) (hφθ : φ < θ) (h2θφ : 2 * θ - φ < Real.pi) :
    ∠ (reflectedBasePoint L θ φ) (lidEdgeC L θ) hingeB = θ - φ := by
  obtain ⟨s, hs, hray⟩ := reflectedBasePoint_on_reflected_ray hL hφ hφθ h2θφ
  have hvec : s • ((lidEdgeC L θ + reflectedDir θ φ) -ᵥ lidEdgeC L θ) =
      reflectedBasePoint L θ φ -ᵥ lidEdgeC L θ := by
    rw [hray]
    simp
  rw [EuclideanGeometry.angle_smul_left_of_pos
    (p₄ := lidEdgeC L θ + reflectedDir θ φ) hingeB hs hvec]
  exact angle_reflectedDir_lid_eq hL hφ hφθ (theta_lt_pi_of_bounds hφθ h2θφ)

/-- Figure 2 symbolic formula 1 in degrees: `radToDeg (∠ D C B) = radToDeg θ - radToDeg φ`. -/
theorem angle_reflectedBasePoint_lid_hingeB_deg {L θ φ : ℝ}
    (hL : 0 < L) (hφ : 0 < φ) (hφθ : φ < θ) (h2θφ : 2 * θ - φ < Real.pi) :
    radToDeg (∠ (reflectedBasePoint L θ φ) (lidEdgeC L θ) hingeB) =
      radToDeg θ - radToDeg φ := by
  rw [angle_reflectedBasePoint_lid_hingeB hL hφ hφθ h2θφ, radToDeg_sub]

/-- Figure 2 symbolic formula 2: the angle `∠ B D C` at the base intersection point `D` equals
`π - 2 * θ + φ`. -/
theorem angle_hingeB_reflectedBasePoint_lid {L θ φ : ℝ}
    (hL : 0 < L) (hφ : 0 < φ) (hφθ : φ < θ) (h2θφ : 2 * θ - φ < Real.pi) :
    ∠ hingeB (reflectedBasePoint L θ φ) (lidEdgeC L θ) = Real.pi - 2 * θ + φ := by
  obtain ⟨s, hs, hray⟩ := reflectedBasePoint_on_reflected_ray hL hφ hφθ h2θφ
  have hsin1 : 0 < Real.sin (θ - φ) := sin_theta_sub_phi_pos hφ hφθ h2θφ
  have hsin2 : 0 < Real.sin (2 * θ - φ) := sin_two_theta_sub_phi_pos hφ hφθ h2θφ
  set xD : ℝ := L * Real.sin (θ - φ) / Real.sin (2 * θ - φ)
  have hxD : 0 < xD := div_pos (mul_pos hL hsin1) hsin2
  have hBD : hingeB -ᵥ reflectedBasePoint L θ φ = xD • mkPlane (-1) 0 := by
    apply plane_ext <;> simp [xD]
  have hCD : lidEdgeC L θ -ᵥ reflectedBasePoint L θ φ = s • (-reflectedDir θ φ) := by
    rw [hray]
    apply plane_ext <;> simp
  rw [EuclideanGeometry.angle, hBD, hCD,
    InnerProductGeometry.angle_smul_left_of_pos _ _ hxD,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hs,
    InnerProductGeometry.angle]
  have hnorm1 : ‖mkPlane (-1) 0‖ = 1 := norm_eq_one_of_sq_add_sq (by simp)
  have hnorm2 : ‖-reflectedDir θ φ‖ = 1 := by rw [norm_neg, norm_reflectedDir]
  have hinner : inner ℝ (mkPlane (-1) 0) (-reflectedDir θ φ) =
      Real.cos (Real.pi - 2 * θ + φ) := by
    rw [inner_plane]
    have hpi : Real.pi - 2 * θ + φ = Real.pi - (2 * θ - φ) := by ring
    simp only [mkPlane_zero, mkPlane_one, PiLp.neg_apply, reflectedDir_zero,
      reflectedDir_one, neg_neg, zero_mul, add_zero]
    rw [hpi, Real.cos_pi_sub]
    ring
  rw [hnorm1, hnorm2, mul_one, div_one, hinner]
  exact Real.arccos_cos (by linarith) (by linarith)

/-- Figure 2 symbolic formula 2 in degrees:
`radToDeg (∠ B D C) = 180 - 2 * radToDeg θ + radToDeg φ`. -/
theorem angle_hingeB_reflectedBasePoint_lid_deg {L θ φ : ℝ}
    (hL : 0 < L) (hφ : 0 < φ) (hφθ : φ < θ) (h2θφ : 2 * θ - φ < Real.pi) :
    radToDeg (∠ hingeB (reflectedBasePoint L θ φ) (lidEdgeC L θ)) =
      180 - 2 * radToDeg θ + radToDeg φ := by
  rw [angle_hingeB_reflectedBasePoint_lid hL hφ hφθ h2θφ, radToDeg_add, radToDeg_sub,
    radToDeg_pi]
  simp only [radToDeg_apply]
  ring

/-- The three interior angles of triangle `CBD` sum to `π`. -/
theorem triangle_angle_sum_BCD {L θ φ : ℝ}
    (hL : 0 < L) (hφ : 0 < φ) (hφθ : φ < θ) (h2θφ : 2 * θ - φ < Real.pi) :
    ∠ (lidEdgeC L θ) hingeB (reflectedBasePoint L θ φ) +
        ∠ (reflectedBasePoint L θ φ) (lidEdgeC L θ) hingeB +
        ∠ hingeB (reflectedBasePoint L θ φ) (lidEdgeC L θ) = Real.pi := by
  have hsin1 : 0 < Real.sin (θ - φ) := sin_theta_sub_phi_pos hφ hφθ h2θφ
  have hsin2 : 0 < Real.sin (2 * θ - φ) := sin_two_theta_sub_phi_pos hφ hφθ h2θφ
  have hr : 0 < Real.sin (θ - φ) / Real.sin (2 * θ - φ) := div_pos hsin1 hsin2
  have hDB : (Real.sin (θ - φ) / Real.sin (2 * θ - φ)) • (baseEdgeA L -ᵥ hingeB) =
      reflectedBasePoint L θ φ -ᵥ hingeB := by
    apply plane_ext
    · simp only [PiLp.smul_apply, PiLp.sub_apply, vsub_eq_sub, baseEdgeA_zero, hingeB_zero,
        sub_zero, reflectedBasePoint_zero, smul_eq_mul]
      ring
    · simp
  rw [EuclideanGeometry.angle_smul_right_of_pos
      (p₄ := baseEdgeA L) (lidEdgeC L θ) hr hDB,
    angle_lid_base hL (lt_trans hφ hφθ) (theta_lt_pi_of_bounds hφθ h2θφ),
    angle_reflectedBasePoint_lid_hingeB hL hφ hφθ h2θφ,
    angle_hingeB_reflectedBasePoint_lid hL hφ hφθ h2θφ]
  ring

private theorem sin_half_theta_pos {θ φ : ℝ}
    (hφ : 0 < φ) (hφθ : φ < θ) (h2θφ : 2 * θ - φ < Real.pi) :
    0 < Real.sin (θ / 2) := by
  have hθpi : θ < Real.pi := theta_lt_pi_of_bounds hφθ h2θφ
  have hθ0 : 0 < θ := lt_trans hφ hφθ
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

private theorem sin_sub_sin_factor (θ φ : ℝ) :
    Real.sin (2 * θ - φ) - Real.sin (θ - φ) =
      2 * Real.sin (θ / 2) * Real.cos ((3 * θ - 2 * φ) / 2) := by
  have h := Real.sin_sub_sin (2 * θ - φ) (θ - φ)
  have h1 : (2 * θ - φ - (θ - φ)) / 2 = θ / 2 := by ring
  have h2 : (2 * θ - φ + (θ - φ)) / 2 = (3 * θ - 2 * φ) / 2 := by ring
  rw [h1, h2] at h
  exact h

/-- Optimal lid angle characterization (geometric form): the reflected ray from the lid tip `C`
hits the outer base edge `A` (`reflectedBasePoint L θ φ = baseEdgeA L`) if and only if
`θ = (π + 2 * φ) / 3`. -/
theorem reflectedBasePoint_eq_baseEdgeA_iff {L θ φ : ℝ}
    (hL : 0 < L) (hφ : 0 < φ) (hφθ : φ < θ) (h2θφ : 2 * θ - φ < Real.pi) :
    reflectedBasePoint L θ φ = baseEdgeA L ↔ θ = (Real.pi + 2 * φ) / 3 := by
  have hsin2 : 0 < Real.sin (2 * θ - φ) := sin_two_theta_sub_phi_pos hφ hφθ h2θφ
  have hsin_half : 0 < Real.sin (θ / 2) := sin_half_theta_pos hφ hφθ h2θφ
  constructor
  · intro heq
    have h0 := congr_arg (fun p : Plane ↦ p 0) heq
    simp only [reflectedBasePoint_zero, baseEdgeA_zero] at h0
    have hsin_eq : Real.sin (θ - φ) = Real.sin (2 * θ - φ) := by
      have hm : L * Real.sin (θ - φ) = L * Real.sin (2 * θ - φ) := by
        rw [div_eq_iff (ne_of_gt hsin2)] at h0
        linarith
      exact mul_left_cancel₀ (ne_of_gt hL) hm
    have hprod : 2 * Real.sin (θ / 2) * Real.cos ((3 * θ - 2 * φ) / 2) = 0 := by
      rw [← sin_sub_sin_factor, hsin_eq, sub_self]
    have hcos_zero : Real.cos ((3 * θ - 2 * φ) / 2) = 0 := by
      rcases mul_eq_zero.mp hprod with h2s | hc
      · exfalso
        linarith
      · exact hc
    have hmid_eq : (3 * θ - 2 * φ) / 2 = Real.pi / 2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩) hcos_zero
      · have hneg : Real.cos ((3 * θ - 2 * φ) / 2) < 0 := by
          have : Real.cos ((3 * θ - 2 * φ) / 2) =
              -Real.cos (Real.pi - (3 * θ - 2 * φ) / 2) := by
            rw [Real.cos_pi_sub, neg_neg]
          rw [this]
          linarith [Real.cos_pos_of_mem_Ioo
            (⟨by linarith, by linarith⟩ :
              Real.pi - (3 * θ - 2 * φ) / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))]
        exact ne_of_lt hneg hcos_zero
    linarith
  · intro hθ
    have hmid : (3 * θ - 2 * φ) / 2 = Real.pi / 2 := by linarith
    have hdiff : Real.sin (2 * θ - φ) - Real.sin (θ - φ) = 0 := by
      rw [sin_sub_sin_factor, hmid, Real.cos_pi_div_two, mul_zero]
    have hsin_eq : Real.sin (θ - φ) = Real.sin (2 * θ - φ) := by linarith
    apply plane_ext
    · simp only [reflectedBasePoint_zero, baseEdgeA_zero, hsin_eq]
      exact mul_div_cancel_right₀ L (ne_of_gt hsin2)
    · simp

/-- Optimal lid angle characterization (Figure 2 symbolic equation form): equating the two base
angles `∠ D C B` and `∠ B D C` of `△CBD` yields `θ = (π + 2 * φ) / 3`. -/
theorem optimal_lid_angle_iff_equal_base_angles {L θ φ : ℝ}
    (hL : 0 < L) (hφ : 0 < φ) (hφθ : φ < θ) (h2θφ : 2 * θ - φ < Real.pi) :
    ∠ (reflectedBasePoint L θ φ) (lidEdgeC L θ) hingeB =
        ∠ hingeB (reflectedBasePoint L θ φ) (lidEdgeC L θ) ↔
      θ = (Real.pi + 2 * φ) / 3 := by
  rw [angle_reflectedBasePoint_lid_hingeB hL hφ hφθ h2θφ,
    angle_hingeB_reflectedBasePoint_lid hL hφ hφθ h2θφ]
  constructor <;> intro h <;> linarith

/-- Optimal lid angle characterization in degrees:
`radToDeg (∠ D C B) = radToDeg (∠ B D C) ↔ radToDeg θ = (180 + 2 * radToDeg φ) / 3`. -/
theorem optimal_lid_angle_deg_iff {L θ φ : ℝ}
    (hL : 0 < L) (hφ : 0 < φ) (hφθ : φ < θ) (h2θφ : 2 * θ - φ < Real.pi) :
    radToDeg (∠ (reflectedBasePoint L θ φ) (lidEdgeC L θ) hingeB) =
        radToDeg (∠ hingeB (reflectedBasePoint L θ φ) (lidEdgeC L θ)) ↔
      radToDeg θ = (180 + 2 * radToDeg φ) / 3 := by
  rw [angle_reflectedBasePoint_lid_hingeB_deg hL hφ hφθ h2θφ,
    angle_hingeB_reflectedBasePoint_lid_deg hL hφ hφθ h2θφ]
  constructor <;> intro h <;> linarith

/-- Capture regime: when `φ < θ < (π + 2 * φ) / 3` (with `2 * θ - φ < π`), the reflected ray
from `C` lands strictly inside the box base (`0 < x_D < L`). -/
theorem reflectedBasePoint_captured_of_lt_optimal {L θ φ : ℝ}
    (hL : 0 < L) (hφ : 0 < φ) (hφθ : φ < θ)
    (hθ_opt : θ < (Real.pi + 2 * φ) / 3) (h2θφ : 2 * θ - φ < Real.pi) :
    0 < (reflectedBasePoint L θ φ) 0 ∧ (reflectedBasePoint L θ φ) 0 < L := by
  have hsin1 : 0 < Real.sin (θ - φ) := sin_theta_sub_phi_pos hφ hφθ h2θφ
  have hsin2 : 0 < Real.sin (2 * θ - φ) := sin_two_theta_sub_phi_pos hφ hφθ h2θφ
  have hsin_half : 0 < Real.sin (θ / 2) := sin_half_theta_pos hφ hφθ h2θφ
  have hcos_pos : 0 < Real.cos ((3 * θ - 2 * φ) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin_lt : Real.sin (θ - φ) < Real.sin (2 * θ - φ) := by
    have hpos : 0 < Real.sin (2 * θ - φ) - Real.sin (θ - φ) := by
      rw [sin_sub_sin_factor]
      positivity
    linarith
  refine ⟨div_pos (mul_pos hL hsin1) hsin2, ?_⟩
  rw [reflectedBasePoint_zero, div_lt_iff₀ hsin2]
  exact mul_lt_mul_of_pos_left hsin_lt hL

/-- Spillage regime: when `(π + 2 * φ) / 3 < θ` with `2 * θ - φ < π` (equivalently
`θ < (π + φ) / 2`), the reflected ray from `C` overshoots the outer base edge `A` (`x_D > L`),
as illustrated by point `D` in Figure 2. -/
theorem reflectedBasePoint_spills_of_gt_optimal {L θ φ : ℝ}
    (hL : 0 < L) (hφ : 0 < φ) (hθ_opt : (Real.pi + 2 * φ) / 3 < θ) (h2θφ : 2 * θ - φ < Real.pi) :
    L < (reflectedBasePoint L θ φ) 0 := by
  have hφθ : φ < θ := by linarith [Real.pi_pos]
  have hsin2 : 0 < Real.sin (2 * θ - φ) := sin_two_theta_sub_phi_pos hφ hφθ h2θφ
  have hsin_half : 0 < Real.sin (θ / 2) := sin_half_theta_pos hφ hφθ h2θφ
  have hcos_neg : Real.cos ((3 * θ - 2 * φ) / 2) < 0 := by
    have hpi : Real.cos ((3 * θ - 2 * φ) / 2) =
        -Real.cos (Real.pi - (3 * θ - 2 * φ) / 2) := by
      rw [Real.cos_pi_sub, neg_neg]
    rw [hpi]
    have hc : 0 < Real.cos (Real.pi - (3 * θ - 2 * φ) / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    linarith
  have hsin_gt : Real.sin (2 * θ - φ) < Real.sin (θ - φ) := by
    have hneg : Real.sin (2 * θ - φ) - Real.sin (θ - φ) < 0 := by
      rw [sin_sub_sin_factor]
      have : 0 < 2 * Real.sin (θ / 2) := by positivity
      nlinarith
    linarith
  rw [reflectedBasePoint_zero, lt_div_iff₀ hsin2]
  exact mul_lt_mul_of_pos_left hsin_gt hL

/-- Concrete intended-domain witness (`L = 1`, `φ = π / 6`, `θ = 4 * π / 9`, i.e., `30°` sun
elevation and `80°` optimal lid angle) verifying all hypotheses and main conclusions. -/
theorem boxSolarCooker_concrete_witness :
    0 < Real.pi / 6 ∧
      Real.pi / 6 < 4 * Real.pi / 9 ∧
      2 * (4 * Real.pi / 9) - Real.pi / 6 < Real.pi ∧
      reflectedBasePoint 1 (4 * Real.pi / 9) (Real.pi / 6) = baseEdgeA 1 ∧
      ∠ (reflectedBasePoint 1 (4 * Real.pi / 9) (Real.pi / 6))
          (lidEdgeC 1 (4 * Real.pi / 9)) hingeB = 5 * Real.pi / 18 ∧
      ∠ hingeB (reflectedBasePoint 1 (4 * Real.pi / 9) (Real.pi / 6))
          (lidEdgeC 1 (4 * Real.pi / 9)) = 5 * Real.pi / 18 := by
  have hL : (0 : ℝ) < 1 := zero_lt_one
  have hφ : 0 < Real.pi / 6 := by linarith [Real.pi_pos]
  have hφθ : Real.pi / 6 < 4 * Real.pi / 9 := by linarith [Real.pi_pos]
  have h2θφ : 2 * (4 * Real.pi / 9) - Real.pi / 6 < Real.pi := by linarith [Real.pi_pos]
  have hopt : (4 * Real.pi / 9 : ℝ) = (Real.pi + 2 * (Real.pi / 6)) / 3 := by ring
  refine ⟨hφ, hφθ, h2θφ, ?_, ?_, ?_⟩
  · exact (reflectedBasePoint_eq_baseEdgeA_iff hL hφ hφθ h2θφ).mpr hopt
  · rw [angle_reflectedBasePoint_lid_hingeB hL hφ hφθ h2θφ]
    ring
  · rw [angle_hingeB_reflectedBasePoint_lid hL hφ hφθ h2θφ]
    ring

end Papers.arxiv_2401_13701.BoxSolarCooker
