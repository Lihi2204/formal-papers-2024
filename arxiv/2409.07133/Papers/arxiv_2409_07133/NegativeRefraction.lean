module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. M. Lawrie, T. A. Starkey, G. Tanner, D.
   B. Moore, P. Savage, G. J. Chaplain, "Application of Quantum Graph Theory to Metamaterial
   Design: Negative Refraction of Acoustic Waveguide Modes", arXiv:2409.07133 (v1),
   https://arxiv.org/abs/2409.07133v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_07133.SecularDispersion
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Isofrequency Topology, Group Velocity, and Negative Refraction

This module formalizes the real-valued dispersion relation, isofrequency contour curvature
(elliptic vs. hyperbolic Hessian determinant), implicit group velocity `v_g = c ∇_k k`,
non-collinearity of phase and group velocities, Snell's-law conservation of tangential wavevector
across an isotropic/anisotropic interface, and negative refraction of acoustic waveguide modes.

## Main declarations

* `Papers.arxiv_2409_07133.dispersionFn`: the real quantum graph dispersion function
  `D(ℓ_x, ℓ_y, ℓ, k, k_x, k_y) = sin(k ℓ_y) cos(k_x ℓ) + sin(k ℓ_x) cos(k_y ℓ) - sin(k(ℓ_x + ℓ_y))`.
* `Papers.arxiv_2409_07133.dispersionFn_eq_zero_iff_secular`: equivalence between `D = 0` and
  `det(I - U(k, k_x, k_y)) = 0` for real parameters.
* `Papers.arxiv_2409_07133.dispersionFn_hessian_det`: closed-form isofrequency Hessian
  determinant `ℓ^4 sin(k ℓ_x) sin(k ℓ_y) cos(k_x ℓ) cos(k_y ℓ)`.
* `Papers.arxiv_2409_07133.isotropic_dispersion_elliptic`: strict positivity of the isofrequency
  Hessian determinant in the isotropic regime (`ℓ_x = ℓ_y = ℓ`).
* `Papers.arxiv_2409_07133.anisotropic_dispersion_hyperbolic`: strict negativity of the
  isofrequency Hessian determinant in the space-coiled anisotropic regime (`ℓ_x = ℓ, ℓ_y = 4 ℓ`)
  for `π / 4 < k ℓ < π / 2`.
* `Papers.arxiv_2409_07133.groupVelocity_eq_of_dispersion_branch`: implicit differentiation
  formula for the acoustic group velocity `v_g = c ∇_k k`.
* `Papers.arxiv_2409_07133.phase_group_velocity_noncollinear`: non-vanishing of the 2D cross
  product `k_x v_{g,y} - k_y v_{g,x}` in the hyperbolic regime.
* `Papers.arxiv_2409_07133.snell_interface_negative_refraction`: opposite signs of `v_{g,y}`
  across an isotropic/anisotropic interface with conserved frequency and `k_y`.
* `Papers.arxiv_2409_07133.exists_negative_refraction_interface_mode`: constructive existence
  of an exact coupled interface mode at `k ℓ = 5 π / 12`, `k_y ℓ = π / 3` exhibiting negative
  refraction.

## Source correspondence

* `ArXiV_Version.tex` (`arXiv:2409.07133v1`), Section 2
  (linear acoustic dispersion `k = ω / c` and Eqs. `\label{Graph Dissipative Properties}`–
  `\label{Graph Free Space Dissipative Properties}`) and Section 3 (`Experimental validation`,
  Subsections 3.1–3.2 and Figure 3 `UnitCells_PlusDispersionIsos4.pdf`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_07133

/-- Real-valued dispersion function `D(ℓ_x, ℓ_y, ℓ, k, k_x, k_y)` of the square quantum graph,
whose zero locus defines the dispersion surfaces and isofrequency contours. -/
noncomputable def dispersionFn (ℓ_x ℓ_y ℓ k k_x k_y : ℝ) : ℝ :=
  Real.sin (k * ℓ_y) * Real.cos (k_x * ℓ) +
    Real.sin (k * ℓ_x) * Real.cos (k_y * ℓ) -
    Real.sin (k * (ℓ_x + ℓ_y))

theorem dispersionFn_def (ℓ_x ℓ_y ℓ k k_x k_y : ℝ) :
    dispersionFn ℓ_x ℓ_y ℓ k k_x k_y =
      Real.sin (k * ℓ_y) * Real.cos (k_x * ℓ) +
        Real.sin (k * ℓ_x) * Real.cos (k_y * ℓ) -
        Real.sin (k * (ℓ_x + ℓ_y)) := by rfl

/-- For real geometric lengths `ℓ_x, ℓ_y, ℓ`, wavenumber `k`, and Bloch wavevector `(k_x, k_y)`,
vanishing of `dispersionFn` is equivalent to the quantum graph secular equation
`det(I - U(k, k_x, k_y)) = 0`. -/
theorem dispersionFn_eq_zero_iff_secular (ℓ_x ℓ_y ℓ k k_x k_y : ℝ) :
    dispersionFn ℓ_x ℓ_y ℓ k k_x k_y = 0 ↔
      (1 - quantumMap ℓ_x ℓ_y k k_x k_y ℓ).det = 0 := by
  rw [secular_eq_iff_anisotropic_dispersion, dispersionFn_def, sub_eq_zero]
  norm_cast
  rw [eq_comm]

/-- In the isotropic case `ℓ_x = ℓ_y = ℓ`, `dispersionFn` factors into the Dirichlet branch
`sin(k ℓ) = 0` and the free-space propagating branch `cos(k_x ℓ) + cos(k_y ℓ) - 2 cos(k ℓ) = 0`. -/
theorem dispersionFn_isotropic_eq (ℓ k k_x k_y : ℝ) :
    dispersionFn ℓ ℓ ℓ k k_x k_y =
      Real.sin (k * ℓ) * (Real.cos (k_x * ℓ) + Real.cos (k_y * ℓ) - 2 * Real.cos (k * ℓ)) := by
  rw [dispersionFn_def]
  have h2 : k * (ℓ + ℓ) = 2 * (k * ℓ) := by ring
  rw [h2, Real.sin_two_mul]
  ring

/-- Partial derivative `∂D / ∂k_x = -ℓ sin(k ℓ_y) sin(k_x ℓ)`. -/
noncomputable def dispersionFnDerivKx (_ℓ_x ℓ_y ℓ k k_x _k_y : ℝ) : ℝ :=
  -ℓ * Real.sin (k * ℓ_y) * Real.sin (k_x * ℓ)

/-- Partial derivative `∂D / ∂k_y = -ℓ sin(k ℓ_x) sin(k_y ℓ)`. -/
noncomputable def dispersionFnDerivKy (ℓ_x _ℓ_y ℓ k _k_x k_y : ℝ) : ℝ :=
  -ℓ * Real.sin (k * ℓ_x) * Real.sin (k_y * ℓ)

/-- Partial derivative `∂D / ∂k` with respect to the scalar wavenumber `k`. -/
noncomputable def dispersionFnDerivK (ℓ_x ℓ_y ℓ k k_x k_y : ℝ) : ℝ :=
  ℓ_y * Real.cos (k * ℓ_y) * Real.cos (k_x * ℓ) +
    ℓ_x * Real.cos (k * ℓ_x) * Real.cos (k_y * ℓ) -
    (ℓ_x + ℓ_y) * Real.cos (k * (ℓ_x + ℓ_y))

theorem dispersionFn_hasDerivAt_kx (ℓ_x ℓ_y ℓ k k_x k_y : ℝ) :
    HasDerivAt (fun x ↦ dispersionFn ℓ_x ℓ_y ℓ k x k_y)
      (dispersionFnDerivKx ℓ_x ℓ_y ℓ k k_x k_y) k_x := by
  unfold dispersionFn dispersionFnDerivKx
  have h1 : HasDerivAt (fun x ↦ x * ℓ) ℓ k_x := by
    simpa using (hasDerivAt_id k_x).mul_const ℓ
  have h3 := (h1.cos.const_mul (Real.sin (k * ℓ_y))).add_const
    (Real.sin (k * ℓ_x) * Real.cos (k_y * ℓ))
  have h4 := h3.sub_const (Real.sin (k * (ℓ_x + ℓ_y)))
  convert h4 using 1
  ring

theorem dispersionFn_hasDerivAt_ky (ℓ_x ℓ_y ℓ k k_x k_y : ℝ) :
    HasDerivAt (fun y ↦ dispersionFn ℓ_x ℓ_y ℓ k k_x y)
      (dispersionFnDerivKy ℓ_x ℓ_y ℓ k k_x k_y) k_y := by
  unfold dispersionFn dispersionFnDerivKy
  have h1 : HasDerivAt (fun y ↦ y * ℓ) ℓ k_y := by
    simpa using (hasDerivAt_id k_y).mul_const ℓ
  have h3 := (h1.cos.const_mul (Real.sin (k * ℓ_x))).const_add
    (Real.sin (k * ℓ_y) * Real.cos (k_x * ℓ))
  have h4 := h3.sub_const (Real.sin (k * (ℓ_x + ℓ_y)))
  convert h4 using 1
  ring

theorem dispersionFn_hasDerivAt_k (ℓ_x ℓ_y ℓ k k_x k_y : ℝ) :
    HasDerivAt (fun κ ↦ dispersionFn ℓ_x ℓ_y ℓ κ k_x k_y)
      (dispersionFnDerivK ℓ_x ℓ_y ℓ k k_x k_y) k := by
  unfold dispersionFn dispersionFnDerivK
  have hy : HasDerivAt (fun κ ↦ Real.sin (κ * ℓ_y) * Real.cos (k_x * ℓ))
      (Real.cos (k * ℓ_y) * ℓ_y * Real.cos (k_x * ℓ)) k := by
    have h1 : HasDerivAt (fun κ ↦ κ * ℓ_y) ℓ_y k := by
      simpa using (hasDerivAt_id k).mul_const ℓ_y
    exact h1.sin.mul_const _
  have hx : HasDerivAt (fun κ ↦ Real.sin (κ * ℓ_x) * Real.cos (k_y * ℓ))
      (Real.cos (k * ℓ_x) * ℓ_x * Real.cos (k_y * ℓ)) k := by
    have h1 : HasDerivAt (fun κ ↦ κ * ℓ_x) ℓ_x k := by
      simpa using (hasDerivAt_id k).mul_const ℓ_x
    exact h1.sin.mul_const _
  have hxy : HasDerivAt (fun κ ↦ Real.sin (κ * (ℓ_x + ℓ_y)))
      (Real.cos (k * (ℓ_x + ℓ_y)) * (ℓ_x + ℓ_y)) k := by
    have h1 : HasDerivAt (fun κ ↦ κ * (ℓ_x + ℓ_y)) (ℓ_x + ℓ_y) k := by
      simpa using (hasDerivAt_id k).mul_const (ℓ_x + ℓ_y)
    exact h1.sin
  convert (hy.add hx).sub hxy using 1
  ring

/-- Second-order partial derivative `∂²D / ∂k_x² = -ℓ² sin(k ℓ_y) cos(k_x ℓ)`. -/
noncomputable def dispersionFnSecondDerivKx (_ℓ_x ℓ_y ℓ k k_x _k_y : ℝ) : ℝ :=
  -ℓ ^ 2 * Real.sin (k * ℓ_y) * Real.cos (k_x * ℓ)

/-- Second-order partial derivative `∂²D / ∂k_y² = -ℓ² sin(k ℓ_x) cos(k_y ℓ)`. -/
noncomputable def dispersionFnSecondDerivKy (ℓ_x _ℓ_y ℓ k _k_x k_y : ℝ) : ℝ :=
  -ℓ ^ 2 * Real.sin (k * ℓ_x) * Real.cos (k_y * ℓ)

/-- Mixed second-order partial derivative `∂²D / ∂k_x ∂k_y = 0`. -/
def dispersionFnSecondDerivKxKy (_ℓ_x _ℓ_y _ℓ _k _k_x _k_y : ℝ) : ℝ := 0

theorem dispersionFn_hasDerivAt_kx_kx (ℓ_x ℓ_y ℓ k k_x k_y : ℝ) :
    HasDerivAt (fun x ↦ dispersionFnDerivKx ℓ_x ℓ_y ℓ k x k_y)
      (dispersionFnSecondDerivKx ℓ_x ℓ_y ℓ k k_x k_y) k_x := by
  unfold dispersionFnDerivKx dispersionFnSecondDerivKx
  have h1 : HasDerivAt (fun x ↦ x * ℓ) ℓ k_x := by
    simpa using (hasDerivAt_id k_x).mul_const ℓ
  convert h1.sin.const_mul (-ℓ * Real.sin (k * ℓ_y)) using 1
  ring

theorem dispersionFn_hasDerivAt_ky_ky (ℓ_x ℓ_y ℓ k k_x k_y : ℝ) :
    HasDerivAt (fun y ↦ dispersionFnDerivKy ℓ_x ℓ_y ℓ k k_x y)
      (dispersionFnSecondDerivKy ℓ_x ℓ_y ℓ k k_x k_y) k_y := by
  unfold dispersionFnDerivKy dispersionFnSecondDerivKy
  have h1 : HasDerivAt (fun y ↦ y * ℓ) ℓ k_y := by
    simpa using (hasDerivAt_id k_y).mul_const ℓ
  convert h1.sin.const_mul (-ℓ * Real.sin (k * ℓ_x)) using 1
  ring

theorem dispersionFn_hasDerivAt_kx_ky (ℓ_x ℓ_y ℓ k k_x k_y : ℝ) :
    HasDerivAt (fun y ↦ dispersionFnDerivKx ℓ_x ℓ_y ℓ k k_x y)
      (dispersionFnSecondDerivKxKy ℓ_x ℓ_y ℓ k k_x k_y) k_y :=
  hasDerivAt_const k_y _

/-- Determinant of the `2 × 2` wavevector Hessian `H_{(k_x, k_y)} D` characterizing the Gaussian
curvature type of an isofrequency contour (`> 0` elliptic, `< 0` hyperbolic). -/
noncomputable def dispersionFnHessianDet (ℓ_x ℓ_y ℓ k k_x k_y : ℝ) : ℝ :=
  dispersionFnSecondDerivKx ℓ_x ℓ_y ℓ k k_x k_y *
      dispersionFnSecondDerivKy ℓ_x ℓ_y ℓ k k_x k_y -
    (dispersionFnSecondDerivKxKy ℓ_x ℓ_y ℓ k k_x k_y) ^ 2

/-- Closed-form expression for the `2 × 2` wavevector Hessian determinant of the dispersion
function: `det H_{(k_x, k_y)} D = ℓ^4 sin(k ℓ_x) sin(k ℓ_y) cos(k_x ℓ) cos(k_y ℓ)`. -/
theorem dispersionFn_hessian_det (ℓ_x ℓ_y ℓ k k_x k_y : ℝ) :
    dispersionFnHessianDet ℓ_x ℓ_y ℓ k k_x k_y =
      ℓ ^ 4 * Real.sin (k * ℓ_x) * Real.sin (k * ℓ_y) *
        Real.cos (k_x * ℓ) * Real.cos (k_y * ℓ) := by
  unfold dispersionFnHessianDet dispersionFnSecondDerivKx dispersionFnSecondDerivKy
    dispersionFnSecondDerivKxKy
  ring

/-- In the isotropic square quantum graph (`ℓ_x = ℓ_y = ℓ ≠ 0`), for `0 < k_x ℓ < π / 2`,
`0 < k_y ℓ < π / 2`, and `0 < k ℓ < π`, the isofrequency Hessian determinant is strictly positive
(elliptic dispersion contour). -/
theorem isotropic_dispersion_elliptic {ℓ k k_x k_y : ℝ} (hℓ : ℓ ≠ 0)
    (hk : 0 < k * ℓ ∧ k * ℓ < Real.pi)
    (hkx : 0 < k_x * ℓ ∧ k_x * ℓ < Real.pi / 2)
    (hky : 0 < k_y * ℓ ∧ k_y * ℓ < Real.pi / 2) :
    0 < dispersionFnHessianDet ℓ ℓ ℓ k k_x k_y := by
  rw [dispersionFn_hessian_det]
  have hℓ4 : 0 < ℓ ^ 4 := by positivity
  have hs : 0 < Real.sin (k * ℓ) := Real.sin_pos_of_pos_of_lt_pi hk.1 hk.2
  have hcx : 0 < Real.cos (k_x * ℓ) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hkx.2⟩
  have hcy : 0 < Real.cos (k_y * ℓ) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hky.2⟩
  positivity

/-- In the space-coiled anisotropic square quantum graph (`ℓ_x = ℓ`, `ℓ_y = 4 ℓ`, `ℓ ≠ 0`),
for `0 < k_x ℓ < π / 2`, `0 < k_y ℓ < π / 2`, and `π / 4 < k ℓ < π / 2`, the isofrequency
Hessian determinant is strictly negative (hyperbolic dispersion contour). -/
theorem anisotropic_dispersion_hyperbolic {ℓ k k_x k_y : ℝ} (hℓ : ℓ ≠ 0)
    (hk : Real.pi / 4 < k * ℓ ∧ k * ℓ < Real.pi / 2)
    (hkx : 0 < k_x * ℓ ∧ k_x * ℓ < Real.pi / 2)
    (hky : 0 < k_y * ℓ ∧ k_y * ℓ < Real.pi / 2) :
    dispersionFnHessianDet ℓ (4 * ℓ) ℓ k k_x k_y < 0 := by
  rw [dispersionFn_hessian_det]
  have hℓ4 : 0 < ℓ ^ 4 := by positivity
  have hs1 : 0 < Real.sin (k * ℓ) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have h4eq : k * (4 * ℓ) = 4 * (k * ℓ) := by ring
  have hs4 : Real.sin (k * (4 * ℓ)) < 0 := by
    rw [h4eq]
    have hsub : Real.sin (4 * (k * ℓ)) = -Real.sin (4 * (k * ℓ) - Real.pi) := by
      rw [Real.sin_sub_pi, neg_neg]
    rw [hsub, Left.neg_neg_iff]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcx : 0 < Real.cos (k_x * ℓ) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hkx.2⟩
  have hcy : 0 < Real.cos (k_y * ℓ) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hky.2⟩
  nlinarith [mul_pos (mul_pos hℓ4 hs1) (mul_pos hcx hcy)]

/-- Linear acoustic dispersion relation `ω(k) = c k` relating radian frequency `ω` and edge
wavenumber `k` via the edge sound speed `c`. -/
def acousticFrequency (c k : ℝ) : ℝ := c * k

/-- Derivative of `ω(k(x, y)) = c k(x, y)` equals `c ∂k/∂x` and `c ∂k/∂y`. -/
theorem acousticFrequency_hasDerivAt (c : ℝ) (f : ℝ → ℝ) {x df : ℝ}
    (hf : HasDerivAt f df x) :
    HasDerivAt (fun t ↦ acousticFrequency c (f t)) (c * df) x :=
  hf.const_mul c

/-- Horizontal group velocity `v_{g,x} = -c (∂D / ∂k_x) / (∂D / ∂k)` obtained by implicit
differentiation of the dispersion surface `D(ℓ_x, ℓ_y, ℓ, k, k_x, k_y) = 0`. -/
noncomputable def groupVelocityX (c ℓ_x ℓ_y ℓ k k_x k_y : ℝ) : ℝ :=
  -c * dispersionFnDerivKx ℓ_x ℓ_y ℓ k k_x k_y / dispersionFnDerivK ℓ_x ℓ_y ℓ k k_x k_y

/-- Vertical group velocity `v_{g,y} = -c (∂D / ∂k_y) / (∂D / ∂k)` obtained by implicit
differentiation of the dispersion surface `D(ℓ_x, ℓ_y, ℓ, k, k_x, k_y) = 0`. -/
noncomputable def groupVelocityY (c ℓ_x ℓ_y ℓ k k_x k_y : ℝ) : ℝ :=
  -c * dispersionFnDerivKy ℓ_x ℓ_y ℓ k k_x k_y / dispersionFnDerivK ℓ_x ℓ_y ℓ k k_x k_y

/-- Implicit differentiation of a dispersion branch `k(k_x, k_y)`: if
`D(ℓ_x, ℓ_y, ℓ, k(x, y), x, y)` vanishes identically and `∂D / ∂k ≠ 0`, then the acoustic
frequency gradient `∇_{(k_x, k_y)} (c k)` equals `(groupVelocityX, groupVelocityY)`. -/
theorem groupVelocity_eq_of_dispersion_branch (c ℓ_x ℓ_y ℓ k_x k_y dk_x dk_y : ℝ)
    (k : ℝ → ℝ → ℝ)
    (hbranch : ∀ x y, dispersionFn ℓ_x ℓ_y ℓ (k x y) x y = 0)
    (hdx : HasDerivAt (fun x ↦ k x k_y) dk_x k_x)
    (hdy : HasDerivAt (fun y ↦ k k_x y) dk_y k_y)
    (hDk : dispersionFnDerivK ℓ_x ℓ_y ℓ (k k_x k_y) k_x k_y ≠ 0) :
    HasDerivAt (fun x ↦ acousticFrequency c (k x k_y))
        (groupVelocityX c ℓ_x ℓ_y ℓ (k k_x k_y) k_x k_y) k_x ∧
      HasDerivAt (fun y ↦ acousticFrequency c (k k_x y))
        (groupVelocityY c ℓ_x ℓ_y ℓ (k k_x k_y) k_x k_y) k_y := by
  have hcomp_x :
      HasDerivAt (fun x ↦ dispersionFn ℓ_x ℓ_y ℓ (k x k_y) x k_y)
        (dispersionFnDerivK ℓ_x ℓ_y ℓ (k k_x k_y) k_x k_y * dk_x +
          dispersionFnDerivKx ℓ_x ℓ_y ℓ (k k_x k_y) k_x k_y) k_x := by
    unfold dispersionFn
    have hy : HasDerivAt (fun x ↦ Real.sin (k x k_y * ℓ_y) * Real.cos (x * ℓ))
        ((Real.cos (k k_x k_y * ℓ_y) * (dk_x * ℓ_y)) * Real.cos (k_x * ℓ) +
          Real.sin (k k_x k_y * ℓ_y) * (-Real.sin (k_x * ℓ) * ℓ)) k_x := by
      have ha := (hdx.mul_const ℓ_y).sin
      have hb : HasDerivAt (fun x ↦ Real.cos (x * ℓ)) (-Real.sin (k_x * ℓ) * ℓ) k_x :=
        (by simpa using (hasDerivAt_id k_x).mul_const ℓ : HasDerivAt (fun x ↦ x * ℓ) ℓ k_x).cos
      exact ha.mul hb
    have hx : HasDerivAt (fun x ↦ Real.sin (k x k_y * ℓ_x) * Real.cos (k_y * ℓ))
        ((Real.cos (k k_x k_y * ℓ_x) * (dk_x * ℓ_x)) * Real.cos (k_y * ℓ)) k_x :=
      (hdx.mul_const ℓ_x).sin.mul_const _
    have hxy : HasDerivAt (fun x ↦ Real.sin (k x k_y * (ℓ_x + ℓ_y)))
        (Real.cos (k k_x k_y * (ℓ_x + ℓ_y)) * (dk_x * (ℓ_x + ℓ_y))) k_x :=
      (hdx.mul_const (ℓ_x + ℓ_y)).sin
    convert (hy.add hx).sub hxy using 1
    unfold dispersionFnDerivK dispersionFnDerivKx
    ring
  have hcomp_y :
      HasDerivAt (fun y ↦ dispersionFn ℓ_x ℓ_y ℓ (k k_x y) k_x y)
        (dispersionFnDerivK ℓ_x ℓ_y ℓ (k k_x k_y) k_x k_y * dk_y +
          dispersionFnDerivKy ℓ_x ℓ_y ℓ (k k_x k_y) k_x k_y) k_y := by
    unfold dispersionFn
    have hy : HasDerivAt (fun y ↦ Real.sin (k k_x y * ℓ_y) * Real.cos (k_x * ℓ))
        ((Real.cos (k k_x k_y * ℓ_y) * (dk_y * ℓ_y)) * Real.cos (k_x * ℓ)) k_y :=
      (hdy.mul_const ℓ_y).sin.mul_const _
    have hx : HasDerivAt (fun y ↦ Real.sin (k k_x y * ℓ_x) * Real.cos (y * ℓ))
        ((Real.cos (k k_x k_y * ℓ_x) * (dk_y * ℓ_x)) * Real.cos (k_y * ℓ) +
          Real.sin (k k_x k_y * ℓ_x) * (-Real.sin (k_y * ℓ) * ℓ)) k_y := by
      have ha := (hdy.mul_const ℓ_x).sin
      have hb : HasDerivAt (fun y ↦ Real.cos (y * ℓ)) (-Real.sin (k_y * ℓ) * ℓ) k_y :=
        (by simpa using (hasDerivAt_id k_y).mul_const ℓ : HasDerivAt (fun y ↦ y * ℓ) ℓ k_y).cos
      exact ha.mul hb
    have hxy : HasDerivAt (fun y ↦ Real.sin (k k_x y * (ℓ_x + ℓ_y)))
        (Real.cos (k k_x k_y * (ℓ_x + ℓ_y)) * (dk_y * (ℓ_x + ℓ_y))) k_y :=
      (hdy.mul_const (ℓ_x + ℓ_y)).sin
    convert (hy.add hx).sub hxy using 1
    unfold dispersionFnDerivK dispersionFnDerivKy
    ring
  have hzero_x : dispersionFnDerivK ℓ_x ℓ_y ℓ (k k_x k_y) k_x k_y * dk_x +
      dispersionFnDerivKx ℓ_x ℓ_y ℓ (k k_x k_y) k_x k_y = 0 := by
    have hconst : HasDerivAt (fun x ↦ dispersionFn ℓ_x ℓ_y ℓ (k x k_y) x k_y) 0 k_x := by
      simpa [hbranch] using hasDerivAt_const k_x (0 : ℝ)
    exact hcomp_x.unique hconst
  have hzero_y : dispersionFnDerivK ℓ_x ℓ_y ℓ (k k_x k_y) k_x k_y * dk_y +
      dispersionFnDerivKy ℓ_x ℓ_y ℓ (k k_x k_y) k_x k_y = 0 := by
    have hconst : HasDerivAt (fun y ↦ dispersionFn ℓ_x ℓ_y ℓ (k k_x y) k_x y) 0 k_y := by
      simpa [hbranch] using hasDerivAt_const k_y (0 : ℝ)
    exact hcomp_y.unique hconst
  have hvx : c * dk_x = groupVelocityX c ℓ_x ℓ_y ℓ (k k_x k_y) k_x k_y := by
    unfold groupVelocityX
    field_simp [hDk]
    linear_combination c * hzero_x
  have hvy : c * dk_y = groupVelocityY c ℓ_x ℓ_y ℓ (k k_x k_y) k_x k_y := by
    unfold groupVelocityY
    field_simp [hDk]
    linear_combination c * hzero_y
  exact ⟨hvx ▸ acousticFrequency_hasDerivAt c (fun x ↦ k x k_y) hdx,
    hvy ▸ acousticFrequency_hasDerivAt c (fun y ↦ k k_x y) hdy⟩

/-- Under the regularity hypothesis `∂D / ∂k ≠ 0`, the group velocity vector `(v_{g,x}, v_{g,y})`
is orthogonal to every tangent vector `(δk_x, δk_y)` along an isofrequency contour `D = const`. -/
theorem groupVelocity_orthogonal_isofrequency_tangent (c ℓ_x ℓ_y ℓ k k_x k_y δk_x δk_y : ℝ)
    (hDk : dispersionFnDerivK ℓ_x ℓ_y ℓ k k_x k_y ≠ 0)
    (htan : dispersionFnDerivKx ℓ_x ℓ_y ℓ k k_x k_y * δk_x +
      dispersionFnDerivKy ℓ_x ℓ_y ℓ k k_x k_y * δk_y = 0) :
    groupVelocityX c ℓ_x ℓ_y ℓ k k_x k_y * δk_x +
      groupVelocityY c ℓ_x ℓ_y ℓ k k_x k_y * δk_y = 0 := by
  unfold groupVelocityX groupVelocityY
  calc
    -c * dispersionFnDerivKx ℓ_x ℓ_y ℓ k k_x k_y /
          dispersionFnDerivK ℓ_x ℓ_y ℓ k k_x k_y * δk_x +
        -c * dispersionFnDerivKy ℓ_x ℓ_y ℓ k k_x k_y /
          dispersionFnDerivK ℓ_x ℓ_y ℓ k k_x k_y * δk_y =
      (-c / dispersionFnDerivK ℓ_x ℓ_y ℓ k k_x k_y) *
        (dispersionFnDerivKx ℓ_x ℓ_y ℓ k k_x k_y * δk_x +
          dispersionFnDerivKy ℓ_x ℓ_y ℓ k k_x k_y * δk_y) := by
      field_simp [hDk]
      ring
    _ = 0 := by rw [htan, mul_zero]

/-- Non-collinearity of phase velocity `v_p ∥ (k_x, k_y)` and group velocity `v_g` in the
anisotropic hyperbolic regime: the 2D cross product `k_x v_{g,y} - k_y v_{g,x}` is strictly
nonzero. -/
theorem phase_group_velocity_noncollinear {c ℓ_x ℓ_y ℓ k k_x k_y : ℝ}
    (hc : 0 < c) (hℓ : 0 < ℓ)
    (hkx : 0 < k_x * ℓ ∧ k_x * ℓ < Real.pi / 2)
    (hky : 0 < k_y * ℓ ∧ k_y * ℓ < Real.pi / 2)
    (hsx : 0 < Real.sin (k * ℓ_x))
    (hsy : Real.sin (k * ℓ_y) < 0)
    (hDk : dispersionFnDerivK ℓ_x ℓ_y ℓ k k_x k_y ≠ 0) :
    k_x * groupVelocityY c ℓ_x ℓ_y ℓ k k_x k_y -
      k_y * groupVelocityX c ℓ_x ℓ_y ℓ k k_x k_y ≠ 0 := by
  unfold groupVelocityX groupVelocityY dispersionFnDerivKx dispersionFnDerivKy
  have hkx_pos : 0 < k_x := pos_of_mul_pos_left hkx.1 hℓ.le
  have hky_pos : 0 < k_y := pos_of_mul_pos_left hky.1 hℓ.le
  have hsin_kx : 0 < Real.sin (k_x * ℓ) :=
    Real.sin_pos_of_pos_of_lt_pi hkx.1 (by linarith [Real.pi_pos])
  have hsin_ky : 0 < Real.sin (k_y * ℓ) :=
    Real.sin_pos_of_pos_of_lt_pi hky.1 (by linarith [Real.pi_pos])
  have hnum : 0 < c * ℓ *
      (k_x * Real.sin (k * ℓ_x) * Real.sin (k_y * ℓ) -
        k_y * Real.sin (k * ℓ_y) * Real.sin (k_x * ℓ)) := by
    have ht1 : 0 < k_x * Real.sin (k * ℓ_x) * Real.sin (k_y * ℓ) := by positivity
    have ht2 : k_y * Real.sin (k * ℓ_y) * Real.sin (k_x * ℓ) < 0 := by
      have hneg : 0 < k_y * (-Real.sin (k * ℓ_y)) * Real.sin (k_x * ℓ) := by
        have : 0 < -Real.sin (k * ℓ_y) := neg_pos.mpr hsy
        positivity
      linarith
    nlinarith [mul_pos hc hℓ]
  have hid : k_x * (-c * (-ℓ * Real.sin (k * ℓ_x) * Real.sin (k_y * ℓ)) /
        dispersionFnDerivK ℓ_x ℓ_y ℓ k k_x k_y) -
      k_y * (-c * (-ℓ * Real.sin (k * ℓ_y) * Real.sin (k_x * ℓ)) /
        dispersionFnDerivK ℓ_x ℓ_y ℓ k k_x k_y) =
      c * ℓ * (k_x * Real.sin (k * ℓ_x) * Real.sin (k_y * ℓ) -
        k_y * Real.sin (k * ℓ_y) * Real.sin (k_x * ℓ)) /
      dispersionFnDerivK ℓ_x ℓ_y ℓ k k_x k_y := by ring
  rw [hid]
  exact div_ne_zero hnum.ne' hDk

/-- Snell's-law negative refraction across a `y`-directed interface coupling isotropic Medium I
(`ℓ_x = ℓ_y = ℓ`) and space-coiled anisotropic Medium II (`ℓ_x = ℓ, ℓ_y = 4 ℓ`) at conserved
frequency `ω = c k` (`π / 4 < k ℓ < π / 2`) and conserved tangential wavevector component `k_y`
(`0 < k_y ℓ < π / 2`): both beams propagate forward across the interface (`v_{g,x}^I > 0` and
`v_{g,x}^{II} > 0`), while the transverse group velocity reverses sign (`v_{g,y}^I > 0` and
`v_{g,y}^{II} < 0`). -/
theorem snell_interface_negative_refraction {c ℓ k k_xI k_xII k_y : ℝ}
    (hc : 0 < c) (hℓ : 0 < ℓ)
    (hk : Real.pi / 4 < k * ℓ ∧ k * ℓ < Real.pi / 2)
    (hkxI : 0 < k_xI * ℓ ∧ k_xI * ℓ < Real.pi / 2)
    (hkxII : 0 < k_xII * ℓ ∧ k_xII * ℓ < Real.pi / 2)
    (hky : 0 < k_y * ℓ ∧ k_y * ℓ < Real.pi / 2)
    (hDkI : 0 < dispersionFnDerivK ℓ ℓ ℓ k k_xI k_y)
    (hDkII : dispersionFnDerivK ℓ (4 * ℓ) ℓ k k_xII k_y < 0) :
    0 < groupVelocityX c ℓ ℓ ℓ k k_xI k_y ∧
      0 < groupVelocityX c ℓ (4 * ℓ) ℓ k k_xII k_y ∧
      0 < groupVelocityY c ℓ ℓ ℓ k k_xI k_y ∧
      groupVelocityY c ℓ (4 * ℓ) ℓ k k_xII k_y < 0 := by
  have hs1 : 0 < Real.sin (k * ℓ) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have h4eq : k * (4 * ℓ) = 4 * (k * ℓ) := by ring
  have hs4 : Real.sin (k * (4 * ℓ)) < 0 := by
    rw [h4eq]
    have hsub : Real.sin (4 * (k * ℓ)) = -Real.sin (4 * (k * ℓ) - Real.pi) := by
      rw [Real.sin_sub_pi, neg_neg]
    rw [hsub, Left.neg_neg_iff]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsxI : 0 < Real.sin (k_xI * ℓ) :=
    Real.sin_pos_of_pos_of_lt_pi hkxI.1 (by linarith [Real.pi_pos])
  have hsxII : 0 < Real.sin (k_xII * ℓ) :=
    Real.sin_pos_of_pos_of_lt_pi hkxII.1 (by linarith [Real.pi_pos])
  have hsy : 0 < Real.sin (k_y * ℓ) :=
    Real.sin_pos_of_pos_of_lt_pi hky.1 (by linarith [Real.pi_pos])
  unfold groupVelocityX groupVelocityY dispersionFnDerivKx dispersionFnDerivKy
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hnum : 0 < -c * (-ℓ * Real.sin (k * ℓ) * Real.sin (k_xI * ℓ)) := by
      have : 0 < c * ℓ * Real.sin (k * ℓ) * Real.sin (k_xI * ℓ) := by positivity
      linarith
    exact div_pos hnum hDkI
  · have hnum : -c * (-ℓ * Real.sin (k * (4 * ℓ)) * Real.sin (k_xII * ℓ)) < 0 := by
      have : c * ℓ * Real.sin (k * (4 * ℓ)) * Real.sin (k_xII * ℓ) < 0 := by
        have hpos : 0 < c * ℓ * (-Real.sin (k * (4 * ℓ))) * Real.sin (k_xII * ℓ) := by
          have : 0 < -Real.sin (k * (4 * ℓ)) := neg_pos.mpr hs4
          positivity
        linarith
      linarith
    exact div_pos_of_neg_of_neg hnum hDkII
  · have hnum : 0 < -c * (-ℓ * Real.sin (k * ℓ) * Real.sin (k_y * ℓ)) := by
      have : 0 < c * ℓ * Real.sin (k * ℓ) * Real.sin (k_y * ℓ) := by positivity
      linarith
    exact div_pos hnum hDkI
  · have hnum : 0 < -c * (-ℓ * Real.sin (k * ℓ) * Real.sin (k_y * ℓ)) := by
      have : 0 < c * ℓ * Real.sin (k * ℓ) * Real.sin (k_y * ℓ) := by positivity
      linarith
    exact div_neg_of_pos_of_neg hnum hDkII

private lemma derivK_anisotropic_sample {ℓ : ℝ} (hℓ : 0 < ℓ) :
    dispersionFnDerivK ℓ (4 * ℓ) ℓ (5 * Real.pi / (12 * ℓ))
      (5 * Real.pi / (12 * ℓ)) (Real.pi / (3 * ℓ)) < 0 := by
  unfold dispersionFnDerivK
  set θ := 5 * Real.pi / 12
  have hk_mul : 5 * Real.pi / (12 * ℓ) * ℓ = θ := by
    dsimp only [θ]
    field_simp [hℓ.ne']
  have hky_mul : Real.pi / (3 * ℓ) * ℓ = Real.pi / 3 := by
    field_simp [hℓ.ne']
  have h4 : 5 * Real.pi / (12 * ℓ) * (4 * ℓ) = 2 * Real.pi - Real.pi / 3 := by
    calc
      5 * Real.pi / (12 * ℓ) * (4 * ℓ) = 4 * (5 * Real.pi / (12 * ℓ) * ℓ) := by ring
      _ = 4 * θ := by rw [hk_mul]
      _ = 2 * Real.pi - Real.pi / 3 := by dsimp only [θ]; ring
  have h5 : 5 * Real.pi / (12 * ℓ) * (ℓ + 4 * ℓ) = Real.pi / 12 + 2 * Real.pi := by
    calc
      5 * Real.pi / (12 * ℓ) * (ℓ + 4 * ℓ) = 5 * (5 * Real.pi / (12 * ℓ) * ℓ) := by ring
      _ = 5 * θ := by rw [hk_mul]
      _ = Real.pi / 12 + 2 * Real.pi := by dsimp only [θ]; ring
  rw [h4, h5, hk_mul, hky_mul, Real.cos_two_pi_sub, Real.cos_add_two_pi, Real.cos_pi_div_three]
  have hcos_lt2 : Real.cos θ < Real.cos (Real.pi / 12) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
      (by dsimp only [θ]; linarith [Real.pi_pos]) (by dsimp only [θ]; linarith [Real.pi_pos])
  have hcos_pi12 : 0 < Real.cos (Real.pi / 12) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  nlinarith

/-- Constructive non-vacuity witness: for every lattice period `ℓ > 0` and acoustic wave speed
`c > 0`, at `k = 5 π / (12 ℓ)` and tangential wavevector `k_y = π / (3 ℓ)`, there exist real
normal wavevectors `k_{x,I}, k_{x,II} ∈ (0, π / (2 ℓ))` satisfying both quantum graph secular
equations `det(I - U_I) = 0` and `det(I - U_{II}) = 0`, elliptic vs. hyperbolic isofrequency
curvatures, non-collinear phase and group velocities, and negative refraction across the interface
(`v_{g,x}^I > 0`, `v_{g,x}^{II} > 0`, `v_{g,y}^I > 0`, `v_{g,y}^{II} < 0`). -/
theorem exists_negative_refraction_interface_mode {c ℓ : ℝ} (hc : 0 < c) (hℓ : 0 < ℓ) :
    let k := 5 * Real.pi / (12 * ℓ)
    let k_y := Real.pi / (3 * ℓ)
    ∃ k_xI k_xII : ℝ,
      (0 < k_xI * ℓ ∧ k_xI * ℓ < Real.pi / 2) ∧
      (0 < k_xII * ℓ ∧ k_xII * ℓ < Real.pi / 2) ∧
      (1 - quantumMap ℓ ℓ k k_xI k_y ℓ).det = 0 ∧
      (1 - quantumMap ℓ (4 * ℓ) k k_xII k_y ℓ).det = 0 ∧
      0 < dispersionFnHessianDet ℓ ℓ ℓ k k_xI k_y ∧
      dispersionFnHessianDet ℓ (4 * ℓ) ℓ k k_xII k_y < 0 ∧
      (k_xII * groupVelocityY c ℓ (4 * ℓ) ℓ k k_xII k_y -
        k_y * groupVelocityX c ℓ (4 * ℓ) ℓ k k_xII k_y ≠ 0) ∧
      0 < groupVelocityX c ℓ ℓ ℓ k k_xI k_y ∧
      0 < groupVelocityX c ℓ (4 * ℓ) ℓ k k_xII k_y ∧
      0 < groupVelocityY c ℓ ℓ ℓ k k_xI k_y ∧
      groupVelocityY c ℓ (4 * ℓ) ℓ k k_xII k_y < 0 := by
  intro k k_y
  set θ := 5 * Real.pi / 12
  have hk_mul : k * ℓ = θ := by
    dsimp only [k, θ]
    field_simp [hℓ.ne']
  have hky_mul : k_y * ℓ = Real.pi / 3 := by
    dsimp only [k_y]
    field_simp [hℓ.ne']
  have hcos_gt : (1 / 4 : ℝ) < Real.cos θ := by
    have hsplit : θ = Real.pi / 4 + Real.pi / 6 := by dsimp only [θ]; ring
    rw [hsplit, Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four,
      Real.cos_pi_div_six, Real.sin_pi_div_six]
    have hs2 : (707 / 500 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hs3 : (173 / 100 : ℝ) < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    nlinarith
  have hcos_lt : Real.cos θ < 1 / 2 := by
    change Real.cos (5 * Real.pi / 12) < 1 / 2
    rw [← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  set u := 2 * Real.cos θ - 1 / 2
  have hu0 : 0 < u := by dsimp only [u]; linarith
  have hu1 : u < 1 := by dsimp only [u]; linarith
  refine ⟨Real.arccos u / ℓ, 5 * Real.pi / (12 * ℓ), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hmul : Real.arccos u / ℓ * ℓ = Real.arccos u := div_mul_cancel₀ _ hℓ.ne'
    rw [hmul]
    exact ⟨Real.arccos_pos.mpr hu1, Real.arccos_lt_pi_div_two.mpr hu0⟩
  · rw [hk_mul]
    dsimp only [θ]
    constructor <;> linarith [Real.pi_pos]
  · rw [← dispersionFn_eq_zero_iff_secular, dispersionFn_isotropic_eq]
    have hmul : Real.arccos u / ℓ * ℓ = Real.arccos u := div_mul_cancel₀ _ hℓ.ne'
    rw [hk_mul, hmul, hky_mul, Real.cos_arccos (by linarith) (by linarith), Real.cos_pi_div_three]
    dsimp only [u]
    ring
  · rw [← dispersionFn_eq_zero_iff_secular, dispersionFn_def]
    have h4 : k * (4 * ℓ) = 2 * Real.pi - Real.pi / 3 := by
      calc
        k * (4 * ℓ) = 4 * (k * ℓ) := by ring
        _ = 4 * θ := by rw [hk_mul]
        _ = 2 * Real.pi - Real.pi / 3 := by dsimp only [θ]; ring
    have h5 : k * (ℓ + 4 * ℓ) = Real.pi / 12 + 2 * Real.pi := by
      calc
        k * (ℓ + 4 * ℓ) = 5 * (k * ℓ) := by ring
        _ = 5 * θ := by rw [hk_mul]
        _ = Real.pi / 12 + 2 * Real.pi := by dsimp only [θ]; ring
    have hsub : Real.pi / 12 = θ - Real.pi / 3 := by dsimp only [θ]; ring
    rw [h4, h5, hk_mul, hky_mul, Real.sin_two_pi_sub, Real.sin_add_two_pi, hsub, Real.sin_sub]
    simp only [Real.cos_pi_div_three]
    ring
  · apply isotropic_dispersion_elliptic hℓ.ne'
    · rw [hk_mul]; dsimp only [θ]; constructor <;> linarith [Real.pi_pos]
    · have hmul : Real.arccos u / ℓ * ℓ = Real.arccos u := div_mul_cancel₀ _ hℓ.ne'
      rw [hmul]; exact ⟨Real.arccos_pos.mpr hu1, Real.arccos_lt_pi_div_two.mpr hu0⟩
    · rw [hky_mul]; constructor <;> linarith [Real.pi_pos]
  · apply anisotropic_dispersion_hyperbolic hℓ.ne'
    · rw [hk_mul]; dsimp only [θ]; constructor <;> linarith [Real.pi_pos]
    · rw [hk_mul]; dsimp only [θ]; constructor <;> linarith [Real.pi_pos]
    · rw [hky_mul]; constructor <;> linarith [Real.pi_pos]
  · apply phase_group_velocity_noncollinear hc hℓ
    · rw [hk_mul]; dsimp only [θ]; constructor <;> linarith [Real.pi_pos]
    · rw [hky_mul]; constructor <;> linarith [Real.pi_pos]
    · rw [hk_mul]
      exact Real.sin_pos_of_pos_of_lt_pi (by dsimp only [θ]; linarith [Real.pi_pos])
        (by dsimp only [θ]; linarith [Real.pi_pos])
    · have h4 : k * (4 * ℓ) = 2 * Real.pi - Real.pi / 3 := by
        calc
          k * (4 * ℓ) = 4 * (k * ℓ) := by ring
          _ = 4 * θ := by rw [hk_mul]
          _ = 2 * Real.pi - Real.pi / 3 := by dsimp only [θ]; ring
      rw [h4, Real.sin_two_pi_sub, Real.sin_pi_div_three]
      have : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      linarith
    · exact (derivK_anisotropic_sample hℓ).ne
  · apply snell_interface_negative_refraction hc hℓ
    · rw [hk_mul]; dsimp only [θ]; constructor <;> linarith [Real.pi_pos]
    · have hmul : Real.arccos u / ℓ * ℓ = Real.arccos u := div_mul_cancel₀ _ hℓ.ne'
      rw [hmul]; exact ⟨Real.arccos_pos.mpr hu1, Real.arccos_lt_pi_div_two.mpr hu0⟩
    · rw [hk_mul]; dsimp only [θ]; constructor <;> linarith [Real.pi_pos]
    · rw [hky_mul]; constructor <;> linarith [Real.pi_pos]
    · unfold dispersionFnDerivK
      have hmul : Real.arccos u / ℓ * ℓ = Real.arccos u := div_mul_cancel₀ _ hℓ.ne'
      have h2 : k * (ℓ + ℓ) = 2 * θ := by
        calc
          k * (ℓ + ℓ) = 2 * (k * ℓ) := by ring
          _ = 2 * θ := by rw [hk_mul]
      rw [hk_mul, hmul, hky_mul, h2, Real.cos_arccos (by linarith) (by linarith),
        Real.cos_pi_div_three, Real.cos_two_mul]
      have hsq : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
      have hsin_pos : 0 < Real.sin θ :=
        Real.sin_pos_of_pos_of_lt_pi (by dsimp only [θ]; linarith [Real.pi_pos])
          (by dsimp only [θ]; linarith [Real.pi_pos])
      have hsin_sq : 0 < Real.sin θ ^ 2 := sq_pos_of_pos hsin_pos
      have hid : ℓ * Real.cos θ * u + ℓ * Real.cos θ * (1 / 2) -
          (ℓ + ℓ) * (2 * Real.cos θ ^ 2 - 1) = 2 * ℓ * Real.sin θ ^ 2 := by
        dsimp only [u]
        linear_combination -2 * ℓ * hsq
      rw [hid]
      positivity
    · exact derivK_anisotropic_sample hℓ

end Papers.arxiv_2409_07133
