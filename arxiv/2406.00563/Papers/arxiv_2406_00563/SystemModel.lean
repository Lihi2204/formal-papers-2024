module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Johnny, Shahrokh Valaee, "Reflection
   Map Construction: Enhancing and Speeding Up Indoor Localization", arXiv:2406.00563 (v1),
   https://arxiv.org/abs/2406.00563. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Independence.Integration

/-!
# System Model, Reflector Reconstruction Geometry, and First-Order Error Covariance

This module formalizes Section II and Appendix A
of Johnny and Valaee (`arXiv:2406.00563v1`):

- Two-dimensional Euclidean position carrier `Point2D := EuclideanSpace ℝ (Fin 2)` for base station
  $\mathbf{p}_b$, user transmitter $\mathbf{p}_u$, and environmental reflector locations
  $\mathbf{p}_{s_i} \in \mathcal{M}_s$.
- Angle-of-Arrival (AoA) and Time-of-Arrival (ToA) measurement tuples $(\theta_i, \tau_i) \in
  \mathcal{M}_e$ and measurement variances $(\sigma_{\theta_i}^2, \sigma_{\tau_i}^2) \in
  \mathrm{var}(\mathcal{M}_e)$.
- The ToA ellipse locus $\mathcal{PE}_i$ and the AoA line and ray loci
  $\mathcal{PL}_i$.
- The polar ellipse radius $r(\theta, \tau)$ and the reflector mapping
  function $\mathcal{J}((\tau_i, \theta_i), \mathbf{p}_u)$.
- Complete verification that for $\mathbf{p}_b = (0, 0)$, $\mathbf{p}_u = (d_{ub} \cos \phi,
  d_{ub} \sin \phi)$, and $c_0 \tau_i > d_{ub} = \lVert \mathbf{p}_u \rVert$, the reconstructed
  point $\mathbf{p}_{s_i}$ lies on both the ToA ellipse locus $\mathcal{PE}_i$ and (when
  $\cos \theta_i \ne 0$) the AoA line locus $\mathcal{PL}_i$, satisfies
  $x_{s_i} = \frac{(c_0^2 \tau_i^2 - \lVert \mathbf{p}_u \rVert^2)\cos \theta_i}{2(c_0 \tau_i -
  \lVert \mathbf{p}_u \rVert \cos(\theta_i - \phi))}$ and $y_{s_i} = x_{s_i} \tan \theta_i$, and is
  the unique point on the positive AoA ray intersecting $\mathcal{PE}_i$, proved both for
  `reflectorPointPolar` and directly for `reflectorMap`.
- First-order perturbation equations via exact Fréchet/Gateaux partial
  derivatives of $x_s(\theta, \tau) = r(\theta, \tau)\cos\theta$ and $y_s(\theta, \tau) =
  r(\theta, \tau)\sin\theta$ and of the Cartesian reflector map $\mathcal{J}$, the reflector
  coordinate variances $\sigma_{x_s}^2$ and $\sigma_{y_s}^2$, the exact cross-covariance
  $\sigma_{x_s y_s}$ (together with a counterexample to the omitted $\sin(2\theta)$ factor in
  printed Eq. (41)), and the $2 \times 2$ reflector covariance matrix $\mathbf{V}_s$ with strict
  positive definiteness and invertibility when $c_0 > 0$, $0 \le d_{ub} < c_0 \tau$,
  $\sigma_\theta^2 > 0$, and $\sigma_\tau^2 > 0$.

## Main declarations

- `Papers.arxiv_2406_00563.Point2D`: Euclidean plane `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2406_00563.toaEllipseLocus`: ToA ellipse locus $\mathcal{PE}_i$.
- `Papers.arxiv_2406_00563.aoaLineLocus`, `Papers.arxiv_2406_00563.aoaRayLocus`: AoA line and
  directional ray loci $\mathcal{PL}_i$.
- `Papers.arxiv_2406_00563.reflectorRadius`: polar ellipse radius $r(\theta, \tau)$.
- `Papers.arxiv_2406_00563.reflectorPointPolar`, `Papers.arxiv_2406_00563.reflectorMap`:
  reflector reconstruction map $\mathcal{J}((\tau, \theta), \mathbf{p}_u)$.
- `Papers.arxiv_2406_00563.reflectorMap_x`,
  `Papers.arxiv_2406_00563.reflectorMap_y_eq_x_mul_tan`,
  `Papers.arxiv_2406_00563.reflectorMap_mem_toaEllipseLocus`,
  `Papers.arxiv_2406_00563.reflectorMap_mem_aoaLineLocus`,
  `Papers.arxiv_2406_00563.reflectorMap_unique_on_aoaRayLocus`: coordinate formulas
  `\label{location1}`, `\label{location2}` and intersection uniqueness for `reflectorMap`.
- `Papers.arxiv_2406_00563.hasDerivAt_reflectorPointPolar_x_theta`,
  `Papers.arxiv_2406_00563.hasDerivAt_reflectorPointPolar_x_tau`,
  `Papers.arxiv_2406_00563.hasDerivAt_reflectorPointPolar_y_theta`,
  `Papers.arxiv_2406_00563.hasDerivAt_reflectorPointPolar_y_tau`,
  `Papers.arxiv_2406_00563.differentiableAt_reflectorMap`: chain-rule partial derivatives and
  differentiability of reflector coordinates.
- `Papers.arxiv_2406_00563.reflectorVarX`, `Papers.arxiv_2406_00563.reflectorVarY`,
  `Papers.arxiv_2406_00563.reflectorCovXY`, `Papers.arxiv_2406_00563.reflectorCovMatrix`,
  `Papers.arxiv_2406_00563.reflectorCovMatrixOf`,
  `Papers.arxiv_2406_00563.det_reflectorCovMatrix`: first-order reflector covariance entries and
  $2 \times 2$ covariance matrix $\mathbf{V}_s$.

## Source correspondence

- `\label{sec:system_model}` (`main.tex:437-494`): `Point2D`, `PathMeasurement`,
  `MeasurementVariance`, `toaEllipseLocus`, `aoaLineLocus`, `aoaRayLocus`.
- `\label{ellipsequation}` (`main.tex:466-469`): `toaEllipseLocus`, `mem_toaEllipseLocus_iff`.
- `\label{lineequation}` (`main.tex:472-475`): `aoaLineLocus`, `mem_aoaLineLocus_iff`.
- `\label{location1}`, `\label{location2}` (`main.tex:480-493`, Lemma 1):
  `reflectorPointPolar`, `reflectorMap`, `reflectorPointPolar_x`,
  `reflectorPointPolar_y_eq_x_mul_tan`, `reflectorPointPolar_mem_toaEllipseLocus`,
  `reflectorPointPolar_mem_aoaLineLocus`, `reflectorPointPolar_unique_on_aoaRayLocus`,
  `reflectorMap_x`, `reflectorMap_y_eq_x_mul_tan`, `reflectorMap_mem_toaEllipseLocus`,
  `reflectorMap_mem_aoaRayLocus`, `reflectorMap_mem_aoaLineLocus`,
  `reflectorMap_unique_on_aoaRayLocus`.
- `\label{appendix1}`, `\label{dy}` (`main.tex:870-921`):
  `reflectorRadius`, `reflectorRadius_eq_polar_ellipse`, `hasDerivAt_reflectorX_theta`,
  `hasDerivAt_reflectorX_tau`, `hasDerivAt_reflectorY_theta`, `hasDerivAt_reflectorY_tau`,
  `hasDerivAt_reflectorRadius_theta`, `hasDerivAt_reflectorRadius_tau`,
  `hasDerivAt_reflectorPointPolar_x_theta`, `hasDerivAt_reflectorPointPolar_x_tau`,
  `hasDerivAt_reflectorPointPolar_y_theta`, `hasDerivAt_reflectorPointPolar_y_tau`,
  `reflectorVarX`, `reflectorVarY`, `reflectorCovXY`, `reflectorCovXY_eq_trig`,
  `printedReflectorCovXY_counterexample`, `deltaReflectorX_mul_deltaReflectorY_trig`,
  `integral_deltaReflectorX`, `integral_deltaReflectorY`, `integral_deltaReflectorX_sq`,
  `integral_deltaReflectorY_sq`, `integral_deltaReflectorX_mul_deltaReflectorY`,
  `reflectorCovMatrix`, `reflectorCovMatrixOf`, `det_reflectorCovMatrix`,
  `reflectorCovMatrixOf_det_pos`.

## Formalization notes

- In Appendix A, Eq. (41) (`main.tex:909-913`), the $\sigma_\theta^2$ coefficient in the expansion
  of $\sigma_{x_s y_s} = \mathbb{E}[\Delta x_s \Delta y_s]$ from Eqs. (37)–(38) omits the factor
  $\sin(2\theta)$ multiplying $\frac{1}{2}\left(\left(\frac{\partial r}{\partial \theta}\right)^2 -
  r^2\right)$, and the vanishing $\sigma_{\theta,\tau}$ cross-term at `main.tex:912` misprints the
  $\Delta\theta\Delta\tau$ coefficient. Theorem `printedReflectorCovXY_counterexample` gives a
  concrete counterexample at $\theta = 0$, theorem `reflectorCovXY_eq_trig` proves the exact
  trigonometric identity, and theorem `deltaReflectorX_mul_deltaReflectorY_trig` proves the exact
  bilinear trigonometric expansion.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2406_00563

/-! ### Two-dimensional Euclidean position carrier -/

/-- A point in the two-dimensional Euclidean localization plane $\mathbb{R}^2$ equipped with the
Euclidean $L^2$ norm. -/
abbrev Point2D : Type := EuclideanSpace ℝ (Fin 2)

/-- Constructs a point $(x, y)$ in the two-dimensional Euclidean plane `Point2D`. -/
@[expose] noncomputable def point2D (x y : ℝ) : Point2D :=
  !₂[x, y]

/-- First Cartesian coordinate ($x$-coordinate) of a point in `Point2D`. -/
@[expose] def pointX (p : Point2D) : ℝ :=
  p 0

/-- Second Cartesian coordinate ($y$-coordinate) of a point in `Point2D`. -/
@[expose] def pointY (p : Point2D) : ℝ :=
  p 1

theorem pointX_def (p : Point2D) : pointX p = p 0 := rfl

theorem pointY_def (p : Point2D) : pointY p = p 1 := rfl

@[simp] theorem pointX_point2D (x y : ℝ) : pointX (point2D x y) = x := rfl

@[simp] theorem pointY_point2D (x y : ℝ) : pointY (point2D x y) = y := rfl

@[simp] theorem point2D_apply_zero (x y : ℝ) : point2D x y 0 = x := rfl

@[simp] theorem point2D_apply_one (x y : ℝ) : point2D x y 1 = y := rfl

@[simp] theorem pointX_zero : pointX 0 = 0 := rfl

@[simp] theorem pointY_zero : pointY 0 = 0 := rfl

@[simp] theorem pointX_sub (p q : Point2D) : pointX (p - q) = pointX p - pointX q := rfl

@[simp] theorem pointY_sub (p q : Point2D) : pointY (p - q) = pointY p - pointY q := rfl

@[simp] theorem pointX_add (p q : Point2D) : pointX (p + q) = pointX p + pointX q := rfl

@[simp] theorem pointY_add (p q : Point2D) : pointY (p + q) = pointY p + pointY q := rfl

@[simp] theorem pointX_smul (c : ℝ) (p : Point2D) : pointX (c • p) = c * pointX p := rfl

@[simp] theorem pointY_smul (c : ℝ) (p : Point2D) : pointY (c • p) = c * pointY p := rfl

/-- Extensionality of two-dimensional points via their $x$ and $y$ coordinates. -/
theorem point2D_ext {p q : Point2D} (hx : pointX p = pointX q) (hy : pointY p = pointY q) :
    p = q := by
  ext i; fin_cases i
  · exact hx
  · exact hy

@[simp] theorem point2D_pointX_pointY (p : Point2D) : point2D (pointX p) (pointY p) = p :=
  point2D_ext rfl rfl

@[simp] theorem point2D_zero_zero : point2D 0 0 = 0 :=
  point2D_ext rfl rfl

/-- Squared Euclidean norm in `Point2D` equals the sum of squared Cartesian coordinates. -/
theorem norm_sq_eq_pointX_sq_add_pointY_sq (p : Point2D) :
    ‖p‖ ^ 2 = pointX p ^ 2 + pointY p ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [pointX, pointY]

/-- Squared Euclidean norm of `point2D x y` equals $x^2 + y^2$. -/
@[simp]
theorem norm_point2D_sq (x y : ℝ) : ‖point2D x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [norm_sq_eq_pointX_sq_add_pointY_sq, pointX_point2D, pointY_point2D]

/-- Euclidean norm of `point2D x y` equals $\sqrt{x^2 + y^2}$. -/
theorem norm_point2D (x y : ℝ) : ‖point2D x y‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (point2D x y)), norm_point2D_sq]

/-- Euclidean norm of a radially scaled unit direction vector $(r \cos \theta, r \sin \theta)$
with $r \ge 0$ equals $r$. -/
theorem norm_point2D_mul_cos_sin {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖point2D (r * Real.cos θ) (r * Real.sin θ)‖ = r := by
  have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    calc
      (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 =
          r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [norm_point2D, hsq, Real.sqrt_sq hr]

/-! ### AoA/ToA measurement tuples and variance structures -/

/-- A single reception path measurement $M_i = (\theta_i, \tau_i) \in \mathcal{M}_e$ recorded at the
base station, consisting of the Angle of Arrival `aoa` ($\theta_i$) and Time of Arrival `toa`
($\tau_i$). -/
@[ext]
structure PathMeasurement where
  /-- Measured Angle of Arrival $\theta_i$ (in radians). -/
  aoa : ℝ
  /-- Measured Time of Arrival $\tau_i$ (in seconds). -/
  toa : ℝ

/-- The measured variance pair $M_{\bar{\sigma}_i^2} = (\sigma_{\theta_i}^2, \sigma_{\tau_i}^2) \in
\mathrm{var}(\mathcal{M}_e)$ associated with the $i$-th signal path. -/
@[ext]
structure MeasurementVariance where
  /-- Measured variance $\sigma_{\theta_i}^2$ of the AoA measurement. -/
  varAoa : ℝ
  /-- Measured variance $\sigma_{\tau_i}^2$ of the ToA measurement. -/
  varToa : ℝ

/-! ### ToA ellipse locus and AoA line/ray loci -/

/-- The ToA ellipse locus $\mathcal{PE}_i = \{\mathbf{p} \in \mathbb{R}^2 \mid
\lVert \mathbf{p} - \mathbf{p}_u \rVert + \lVert \mathbf{p} - \mathbf{p}_b \rVert = c_0 \tau_i\}$
of points whose sum of Euclidean distances to the user $\mathbf{p}_u$ and base station
$\mathbf{p}_b$ equals the propagation path length $c_0 \tau_i$. -/
def toaEllipseLocus (p_u p_b : Point2D) (c0 τ : ℝ) : Set Point2D :=
  {p : Point2D | ‖p - p_u‖ + ‖p - p_b‖ = c0 * τ}

theorem toaEllipseLocus_def (p_u p_b : Point2D) (c0 τ : ℝ) :
    toaEllipseLocus p_u p_b c0 τ = {p : Point2D | ‖p - p_u‖ + ‖p - p_b‖ = c0 * τ} := by
  unfold toaEllipseLocus; rfl

@[simp]
theorem mem_toaEllipseLocus_iff (p p_u p_b : Point2D) (c0 τ : ℝ) :
    p ∈ toaEllipseLocus p_u p_b c0 τ ↔ ‖p - p_u‖ + ‖p - p_b‖ = c0 * τ :=
  Iff.rfl

-- Formalizes the empty ellipse case at main.tex:720.
/-- When $c_0 \tau < \lVert \mathbf{p}_u - \mathbf{p}_b \rVert$, the ToA ellipse locus
$\mathcal{PE}_i$ is empty by the triangle inequality. -/
theorem toaEllipseLocus_eq_empty_of_lt_dist {p_u p_b : Point2D} {c0 τ : ℝ}
    (h : c0 * τ < ‖p_u - p_b‖) : toaEllipseLocus p_u p_b c0 τ = ∅ := by
  ext p
  simp only [mem_toaEllipseLocus_iff, Set.mem_empty_iff_false, iff_false]
  intro hp
  have htri : ‖p_u - p_b‖ ≤ ‖p - p_b‖ + ‖p - p_u‖ := by
    simpa [sub_sub_sub_cancel_left] using norm_sub_le (p - p_b) (p - p_u)
  linarith

/-- The AoA line locus $\mathcal{PL}_i = \{\mathbf{p} = (x, y) \in \mathbb{R}^2 \mid
x \ne x_b \land \frac{y - y_b}{x - x_b} = \tan(\theta_i)\}$ through the base station
$\mathbf{p}_b = (x_b, y_b)$ at angle $\theta_i$. -/
def aoaLineLocus (p_b : Point2D) (θ : ℝ) : Set Point2D :=
  {p : Point2D |
    pointX p ≠ pointX p_b ∧ (pointY p - pointY p_b) / (pointX p - pointX p_b) = Real.tan θ}

theorem aoaLineLocus_def (p_b : Point2D) (θ : ℝ) :
    aoaLineLocus p_b θ =
      {p : Point2D |
        pointX p ≠ pointX p_b ∧
          (pointY p - pointY p_b) / (pointX p - pointX p_b) = Real.tan θ} := by
  unfold aoaLineLocus; rfl

@[simp]
theorem mem_aoaLineLocus_iff (p p_b : Point2D) (θ : ℝ) :
    p ∈ aoaLineLocus p_b θ ↔
      pointX p ≠ pointX p_b ∧ (pointY p - pointY p_b) / (pointX p - pointX p_b) = Real.tan θ :=
  Iff.rfl

/-- The directional AoA ray locus emanating from the base station $\mathbf{p}_b$ in the arrival
direction $(\cos \theta, \sin \theta)$, selecting the physically admissible branch of the line
$\mathcal{PL}_i$ on which the arriving ray reaches $\mathbf{p}_b$ at polar angle $\theta$. -/
def aoaRayLocus (p_b : Point2D) (θ : ℝ) : Set Point2D :=
  {p : Point2D | ∃ r > 0, p = p_b + point2D (r * Real.cos θ) (r * Real.sin θ)}

theorem aoaRayLocus_def (p_b : Point2D) (θ : ℝ) :
    aoaRayLocus p_b θ =
      {p : Point2D | ∃ r > 0, p = p_b + point2D (r * Real.cos θ) (r * Real.sin θ)} := by
  unfold aoaRayLocus; rfl

@[simp]
theorem mem_aoaRayLocus_iff (p p_b : Point2D) (θ : ℝ) :
    p ∈ aoaRayLocus p_b θ ↔
      ∃ r > 0, p = p_b + point2D (r * Real.cos θ) (r * Real.sin θ) :=
  Iff.rfl

/-- For any non-vertical arrival angle ($\cos \theta \ne 0$), every point on the directional AoA ray
`aoaRayLocus p_b θ` belongs to the slope-defined AoA line locus `aoaLineLocus p_b θ`. -/
theorem aoaRayLocus_subset_aoaLineLocus (p_b : Point2D) {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    aoaRayLocus p_b θ ⊆ aoaLineLocus p_b θ := by
  rintro p ⟨r, hr, rfl⟩
  refine ⟨?_, ?_⟩
  · simp only [pointX_add, pointX_point2D, ne_eq, add_eq_left]
    exact mul_ne_zero (ne_of_gt hr) hcos
  · simp only [pointY_add, pointY_point2D, add_sub_cancel_left, pointX_add, pointX_point2D]
    rw [mul_div_mul_left (Real.sin θ) (Real.cos θ) (ne_of_gt hr), Real.tan_eq_sin_div_cos]

/-- Away from the vertical line $x = x_b$ ($x - x_b \ne 0$), membership in
`aoaLineLocus p_b θ` is equivalent to $y - y_b = (x - x_b)\tan \theta$. -/
theorem mem_aoaLineLocus_iff_sub_eq_mul_tan {p p_b : Point2D} (θ : ℝ)
    (hx : pointX p - pointX p_b ≠ 0) :
    p ∈ aoaLineLocus p_b θ ↔
      pointY p - pointY p_b = (pointX p - pointX p_b) * Real.tan θ := by
  have hx_ne : pointX p ≠ pointX p_b := sub_ne_zero.mp hx
  rw [mem_aoaLineLocus_iff, and_iff_right hx_ne, div_eq_iff hx, mul_comm]

/-- Away from vertical directions ($\cos \theta \ne 0$) and $x = x_b$, membership in
`aoaLineLocus p_b θ` is equivalent to $(y - y_b)\cos \theta = (x - x_b)\sin \theta$. -/
theorem mem_aoaLineLocus_iff_mul_cos_eq_mul_sin {p p_b : Point2D} {θ : ℝ}
    (hcos : Real.cos θ ≠ 0) (hx : pointX p - pointX p_b ≠ 0) :
    p ∈ aoaLineLocus p_b θ ↔
      (pointY p - pointY p_b) * Real.cos θ = (pointX p - pointX p_b) * Real.sin θ := by
  rw [mem_aoaLineLocus_iff_sub_eq_mul_tan θ hx, Real.tan_eq_sin_div_cos,
    ← mul_div_assoc, eq_div_iff hcos]

/-! ### Polar ellipse radius and reflector reconstruction map (Lemma 1 and Appendix A) -/

/-- The polar radius $r(\theta, \tau) = \frac{c_0^2 \tau^2 - d_{ub}^2}{2(c_0 \tau - d_{ub}
\cos(\theta - \phi))}$ of the reflector point with respect to a base station at the origin and a
transmitter at distance $d_{ub}$ and polar angle $\phi$. -/
noncomputable def reflectorRadius (c0 τ d_ub φ θ : ℝ) : ℝ :=
  (c0 ^ 2 * τ ^ 2 - d_ub ^ 2) / (2 * (c0 * τ - d_ub * Real.cos (θ - φ)))

theorem reflectorRadius_def (c0 τ d_ub φ θ : ℝ) :
    reflectorRadius c0 τ d_ub φ θ =
      (c0 ^ 2 * τ ^ 2 - d_ub ^ 2) / (2 * (c0 * τ - d_ub * Real.cos (θ - φ))) := by
  unfold reflectorRadius; rfl

/-- Equivalence between the polar conic form
$r(\theta) = \frac{a(1 - e^2)}{1 - e\cos(\theta - \phi)}$ in Appendix A with
semi-major axis $a = c_0 \tau / 2$, focal half-distance $c = d_{ub} / 2$, and eccentricity
$e = c / a$, and the explicit radius formula `reflectorRadius c0 τ d_ub φ θ`. -/
theorem reflectorRadius_eq_polar_ellipse {c0 τ d_ub : ℝ} (hτ : c0 * τ ≠ 0) (φ θ : ℝ) :
    let a := c0 * τ / 2
    let c := d_ub / 2
    let e := c / a
    a * (1 - e ^ 2) / (1 - e * Real.cos (θ - φ)) = reflectorRadius c0 τ d_ub φ θ := by
  dsimp only
  rw [reflectorRadius_def]
  have hc0 : c0 ≠ 0 := left_ne_zero_of_mul hτ
  have hτ' : τ ≠ 0 := right_ne_zero_of_mul hτ
  have h1 : c0 * τ / 2 * (1 - (d_ub / 2 / (c0 * τ / 2)) ^ 2) =
      (c0 ^ 2 * τ ^ 2 - d_ub ^ 2) / (2 * (c0 * τ)) := by
    field_simp [hc0, hτ']
  have h2 : 1 - d_ub / 2 / (c0 * τ / 2) * Real.cos (θ - φ) =
      2 * (c0 * τ - d_ub * Real.cos (θ - φ)) / (2 * (c0 * τ)) := by
    field_simp [hc0, hτ']
  rw [h1, h2, div_div_div_cancel_right₀ (mul_ne_zero two_ne_zero hτ)]

/-- The denominator $2(c_0 \tau - d_{ub} \cos(\theta - \phi))$ of `reflectorRadius` is strictly
positive whenever $0 \le d_{ub} < c_0 \tau$. -/
theorem reflectorRadius_denom_pos {c0 τ d_ub : ℝ} (hd : 0 ≤ d_ub) (hτ : d_ub < c0 * τ)
    (φ θ : ℝ) : 0 < 2 * (c0 * τ - d_ub * Real.cos (θ - φ)) := by
  have hcos : d_ub * Real.cos (θ - φ) ≤ d_ub := by
    nlinarith [Real.cos_le_one (θ - φ)]
  linarith

/-- The polar reflector radius $r(\theta, \tau)$ is strictly positive whenever
$0 \le d_{ub} < c_0 \tau$. -/
theorem reflectorRadius_pos {c0 τ d_ub : ℝ} (hd : 0 ≤ d_ub) (hτ : d_ub < c0 * τ) (φ θ : ℝ) :
    0 < reflectorRadius c0 τ d_ub φ θ := by
  rw [reflectorRadius_def]
  apply div_pos
  · nlinarith
  · exact reflectorRadius_denom_pos hd hτ φ θ

/-- The complementary distance $c_0 \tau - r(\theta, \tau)$ from the reflector to the transmitter is
strictly positive whenever $0 \le d_{ub} < c_0 \tau$. -/
theorem sub_reflectorRadius_pos {c0 τ d_ub : ℝ} (hd : 0 ≤ d_ub) (hτ : d_ub < c0 * τ)
    (φ θ : ℝ) : 0 < c0 * τ - reflectorRadius c0 τ d_ub φ θ := by
  rw [reflectorRadius_def]
  have hden : 0 < 2 * (c0 * τ - d_ub * Real.cos (θ - φ)) :=
    reflectorRadius_denom_pos hd hτ φ θ
  rw [sub_div' (ne_of_gt hden)]
  apply div_pos _ hden
  have h_id : c0 * τ * (2 * (c0 * τ - d_ub * Real.cos (θ - φ))) - (c0 ^ 2 * τ ^ 2 - d_ub ^ 2) =
      (c0 * τ - d_ub) ^ 2 + 2 * (c0 * τ) * d_ub * (1 - Real.cos (θ - φ)) := by ring
  rw [h_id]
  have h1 : 0 < (c0 * τ - d_ub) ^ 2 := sq_pos_of_pos (sub_pos.mpr hτ)
  have h2 : 0 ≤ 1 - Real.cos (θ - φ) := sub_nonneg.mpr (Real.cos_le_one (θ - φ))
  have h3 : 0 ≤ c0 * τ := le_of_lt (lt_of_le_of_lt hd hτ)
  have h4 : 0 ≤ 2 * (c0 * τ) * d_ub * (1 - Real.cos (θ - φ)) := by positivity
  linarith

/-- The reconstructed reflector position $\mathbf{p}_{s_i} = (r(\theta_i, \tau_i) \cos \theta_i,
r(\theta_i, \tau_i) \sin \theta_i)$ in polar parameterization with respect to the base station at
the origin and user position $\mathbf{p}_u = (d_{ub} \cos \phi, d_{ub} \sin \phi)$. -/
noncomputable def reflectorPointPolar (c0 τ d_ub φ θ : ℝ) : Point2D :=
  point2D (reflectorRadius c0 τ d_ub φ θ * Real.cos θ)
    (reflectorRadius c0 τ d_ub φ θ * Real.sin θ)

theorem reflectorPointPolar_def (c0 τ d_ub φ θ : ℝ) :
    reflectorPointPolar c0 τ d_ub φ θ =
      point2D (reflectorRadius c0 τ d_ub φ θ * Real.cos θ)
        (reflectorRadius c0 τ d_ub φ θ * Real.sin θ) := by
  unfold reflectorPointPolar; rfl

/-- Explicit $x$-coordinate formula for the reconstructed reflector point (`\label{location1}`,
Lemma 1):
$$x_{s_i} = \frac{(c_0^2 \tau_i^2 - d_{ub}^2) \cos(\theta_i)}{2 (c_0 \tau_i - d_{ub}
\cos(\theta_i - \phi))}.$$ -/
theorem reflectorPointPolar_x (c0 τ d_ub φ θ : ℝ) :
    pointX (reflectorPointPolar c0 τ d_ub φ θ) =
      (c0 ^ 2 * τ ^ 2 - d_ub ^ 2) * Real.cos θ / (2 * (c0 * τ - d_ub * Real.cos (θ - φ))) := by
  simp [reflectorPointPolar, reflectorRadius, div_mul_eq_mul_div]

/-- Explicit $y$-coordinate formula for the reconstructed reflector point in terms of
$r(\theta_i, \tau_i) \sin(\theta_i)$. -/
theorem reflectorPointPolar_y (c0 τ d_ub φ θ : ℝ) :
    pointY (reflectorPointPolar c0 τ d_ub φ θ) =
      (c0 ^ 2 * τ ^ 2 - d_ub ^ 2) * Real.sin θ / (2 * (c0 * τ - d_ub * Real.cos (θ - φ))) := by
  simp [reflectorPointPolar, reflectorRadius, div_mul_eq_mul_div]

/-- Relation $y_{s_i} = x_{s_i} \tan(\theta_i)$ between the reconstructed reflector coordinates
(`\label{location2}`, Lemma 1). -/
theorem reflectorPointPolar_y_eq_x_mul_tan (c0 τ d_ub φ θ : ℝ) (hcos : Real.cos θ ≠ 0) :
    pointY (reflectorPointPolar c0 τ d_ub φ θ) =
      pointX (reflectorPointPolar c0 τ d_ub φ θ) * Real.tan θ := by
  simp only [reflectorPointPolar, pointY_point2D, pointX_point2D, Real.tan_eq_sin_div_cos]
  rw [mul_assoc, mul_div_cancel₀ _ hcos]

/-- Distance from the reconstructed reflector `reflectorPointPolar c0 τ d_ub φ θ` to the base
station at the origin equals `reflectorRadius c0 τ d_ub φ θ` whenever $0 \le d_{ub} < c_0 \tau$. -/
theorem norm_reflectorPointPolar {c0 τ d_ub : ℝ} (hd : 0 ≤ d_ub) (hτ : d_ub < c0 * τ)
    (φ θ : ℝ) : ‖reflectorPointPolar c0 τ d_ub φ θ‖ = reflectorRadius c0 τ d_ub φ θ :=
  norm_point2D_mul_cos_sin (le_of_lt (reflectorRadius_pos hd hτ φ θ)) θ

/-- Distance from the reconstructed reflector `reflectorPointPolar c0 τ d_ub φ θ` to the user at
$\mathbf{p}_u = (d_{ub} \cos \phi, d_{ub} \sin \phi)$ equals $c_0 \tau - r(\theta, \tau)$ whenever
$0 \le d_{ub} < c_0 \tau$. -/
theorem dist_reflectorPointPolar_user {c0 τ d_ub : ℝ} (hd : 0 ≤ d_ub) (hτ : d_ub < c0 * τ)
    (φ θ : ℝ) :
    ‖reflectorPointPolar c0 τ d_ub φ θ - point2D (d_ub * Real.cos φ) (d_ub * Real.sin φ)‖ =
      c0 * τ - reflectorRadius c0 τ d_ub φ θ := by
  set r := reflectorRadius c0 τ d_ub φ θ
  have hden : 2 * (c0 * τ - d_ub * Real.cos (θ - φ)) ≠ 0 :=
    ne_of_gt (reflectorRadius_denom_pos hd hτ φ θ)
  have hr_eq : r * (2 * (c0 * τ - d_ub * Real.cos (θ - φ))) = c0 ^ 2 * τ ^ 2 - d_ub ^ 2 :=
    div_mul_cancel₀ _ hden
  have h_norm_sq :
      ‖reflectorPointPolar c0 τ d_ub φ θ -
          point2D (d_ub * Real.cos φ) (d_ub * Real.sin φ)‖ ^ 2 = (c0 * τ - r) ^ 2 := by
    rw [norm_sq_eq_pointX_sq_add_pointY_sq]
    simp only [reflectorPointPolar, pointX_sub, pointX_point2D, pointY_sub, pointY_point2D]
    have htrig :
        Real.cos θ * Real.cos φ + Real.sin θ * Real.sin φ = Real.cos (θ - φ) :=
      (Real.cos_sub θ φ).symm
    have hcos_sin_θ : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hcos_sin_φ : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
    calc
      (r * Real.cos θ - d_ub * Real.cos φ) ^ 2 + (r * Real.sin θ - d_ub * Real.sin φ) ^ 2 =
          r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) +
            d_ub ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) -
            2 * r * d_ub * (Real.cos θ * Real.cos φ + Real.sin θ * Real.sin φ) := by ring
      _ = r ^ 2 + d_ub ^ 2 - 2 * r * d_ub * Real.cos (θ - φ) := by
        rw [hcos_sin_θ, hcos_sin_φ, htrig]
        ring
      _ = r ^ 2 + d_ub ^ 2 +
            (r * (2 * (c0 * τ - d_ub * Real.cos (θ - φ))) - 2 * r * c0 * τ) := by
        ring
      _ = r ^ 2 + d_ub ^ 2 + (c0 ^ 2 * τ ^ 2 - d_ub ^ 2 - 2 * r * c0 * τ) := by rw [hr_eq]
      _ = (c0 * τ - r) ^ 2 := by ring
  have hpos : 0 ≤ c0 * τ - r := le_of_lt (sub_reflectorRadius_pos hd hτ φ θ)
  rw [← Real.sqrt_sq (norm_nonneg _), h_norm_sq, Real.sqrt_sq hpos]

/-- The reconstructed reflector point `reflectorPointPolar c0 τ d_ub φ θ` belongs to the ToA ellipse
locus $\mathcal{PE}_i$ with base station $\mathbf{p}_b = 0$ and user
$\mathbf{p}_u = (d_{ub}\cos\phi, d_{ub}\sin\phi)$ whenever $0 \le d_{ub} < c_0 \tau$ (Lemma 1). -/
theorem reflectorPointPolar_mem_toaEllipseLocus {c0 τ d_ub : ℝ} (hd : 0 ≤ d_ub)
    (hτ : d_ub < c0 * τ) (φ θ : ℝ) :
    reflectorPointPolar c0 τ d_ub φ θ ∈
      toaEllipseLocus (point2D (d_ub * Real.cos φ) (d_ub * Real.sin φ)) 0 c0 τ := by
  rw [mem_toaEllipseLocus_iff, sub_zero, dist_reflectorPointPolar_user hd hτ φ θ,
    norm_reflectorPointPolar hd hτ φ θ, sub_add_cancel]

/-- The reconstructed reflector point `reflectorPointPolar c0 τ d_ub φ θ` belongs to the directional
AoA ray locus `aoaRayLocus 0 θ` whenever $0 \le d_{ub} < c_0 \tau$. -/
theorem reflectorPointPolar_mem_aoaRayLocus {c0 τ d_ub : ℝ} (hd : 0 ≤ d_ub)
    (hτ : d_ub < c0 * τ) (φ θ : ℝ) :
    reflectorPointPolar c0 τ d_ub φ θ ∈ aoaRayLocus 0 θ := by
  rw [mem_aoaRayLocus_iff]
  exact ⟨reflectorRadius c0 τ d_ub φ θ, reflectorRadius_pos hd hτ φ θ, by
    simp [reflectorPointPolar]⟩

/-- For any non-vertical arrival angle ($\cos \theta \ne 0$), the reconstructed reflector point
`reflectorPointPolar c0 τ d_ub φ θ` belongs to the AoA line locus $\mathcal{PL}_i$ with
$\mathbf{p}_b = 0$ whenever $0 \le d_{ub} < c_0 \tau$ (Lemma 1). -/
theorem reflectorPointPolar_mem_aoaLineLocus {c0 τ d_ub : ℝ} (hd : 0 ≤ d_ub)
    (hτ : d_ub < c0 * τ) (φ : ℝ) {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    reflectorPointPolar c0 τ d_ub φ θ ∈ aoaLineLocus 0 θ :=
  aoaRayLocus_subset_aoaLineLocus 0 hcos (reflectorPointPolar_mem_aoaRayLocus hd hτ φ θ)

/-- The reconstructed reflector point `reflectorPointPolar c0 τ d_ub φ θ` is the unique point in the
intersection $\mathcal{PE}_i \cap \text{aoaRayLocus}(0, \theta)$ of the ToA ellipse and the
directional AoA ray (Lemma 1). -/
theorem reflectorPointPolar_unique_on_aoaRayLocus {c0 τ d_ub : ℝ} (hd : 0 ≤ d_ub)
    (hτ : d_ub < c0 * τ) (φ θ : ℝ) (p : Point2D) :
    p ∈ toaEllipseLocus (point2D (d_ub * Real.cos φ) (d_ub * Real.sin φ)) 0 c0 τ ∩
        aoaRayLocus 0 θ ↔
      p = reflectorPointPolar c0 τ d_ub φ θ := by
  constructor
  · rintro ⟨hell, r, hr, rfl⟩
    rw [zero_add] at hell ⊢
    rw [mem_toaEllipseLocus_iff, sub_zero, norm_point2D_mul_cos_sin (le_of_lt hr)] at hell
    have hr_lt : ‖point2D (r * Real.cos θ) (r * Real.sin θ) -
        point2D (d_ub * Real.cos φ) (d_ub * Real.sin φ)‖ = c0 * τ - r := by linarith
    have hsq : ‖point2D (r * Real.cos θ) (r * Real.sin θ) -
        point2D (d_ub * Real.cos φ) (d_ub * Real.sin φ)‖ ^ 2 = (c0 * τ - r) ^ 2 := by
      rw [hr_lt]
    rw [norm_sq_eq_pointX_sq_add_pointY_sq] at hsq
    simp only [pointX_sub, pointX_point2D, pointY_sub, pointY_point2D] at hsq
    have htrig :
        Real.cos θ * Real.cos φ + Real.sin θ * Real.sin φ = Real.cos (θ - φ) :=
      (Real.cos_sub θ φ).symm
    have hcos_sin_θ : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hcos_sin_φ : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
    have hlin : r * (2 * (c0 * τ - d_ub * Real.cos (θ - φ))) = c0 ^ 2 * τ ^ 2 - d_ub ^ 2 := by
      have h1 :
          (r * Real.cos θ - d_ub * Real.cos φ) ^ 2 + (r * Real.sin θ - d_ub * Real.sin φ) ^ 2 =
            r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) +
              d_ub ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) -
              2 * r * d_ub * (Real.cos θ * Real.cos φ + Real.sin θ * Real.sin φ) := by ring
      rw [h1, hcos_sin_θ, hcos_sin_φ, htrig] at hsq
      linarith
    have hden : 2 * (c0 * τ - d_ub * Real.cos (θ - φ)) ≠ 0 :=
      ne_of_gt (reflectorRadius_denom_pos hd hτ φ θ)
    have hr_val : r = reflectorRadius c0 τ d_ub φ θ := by
      rw [reflectorRadius_def]
      exact eq_div_of_mul_eq hden hlin
    rw [hr_val, reflectorPointPolar_def]
  · rintro rfl
    exact ⟨reflectorPointPolar_mem_toaEllipseLocus hd hτ φ θ,
      reflectorPointPolar_mem_aoaRayLocus hd hτ φ θ⟩

/-- Cartesian coordinate form of the reflector mapping function $\mathcal{J}((\tau, \theta),
\mathbf{p}_u)$ with base station at the origin, applicable to arbitrary user coordinates
$\mathbf{p}_u = (x_u, y_u) \in \mathbb{R}^2$ via $\lVert \mathbf{p}_u \rVert \cos(\theta - \phi) =
x_u \cos \theta + y_u \sin \theta$. -/
noncomputable def reflectorMapRadius (c0 τ θ : ℝ) (p_u : Point2D) : ℝ :=
  (c0 ^ 2 * τ ^ 2 - ‖p_u‖ ^ 2) /
    (2 * (c0 * τ - (pointX p_u * Real.cos θ + pointY p_u * Real.sin θ)))

theorem reflectorMapRadius_def (c0 τ θ : ℝ) (p_u : Point2D) :
    reflectorMapRadius c0 τ θ p_u =
      (c0 ^ 2 * τ ^ 2 - ‖p_u‖ ^ 2) /
        (2 * (c0 * τ - (pointX p_u * Real.cos θ + pointY p_u * Real.sin θ))) := by
  unfold reflectorMapRadius; rfl

/-- The Cartesian reflector mapping function $\mathcal{J}((\tau, \theta), \mathbf{p}_u)$ mapping a
measured ToA/AoA pair $(\tau, \theta)$ and user position $\mathbf{p}_u$ to the corresponding
reflector position $\mathbf{p}_s \in \mathbb{R}^2$. -/
noncomputable def reflectorMap (c0 τ θ : ℝ) (p_u : Point2D) : Point2D :=
  point2D (reflectorMapRadius c0 τ θ p_u * Real.cos θ)
    (reflectorMapRadius c0 τ θ p_u * Real.sin θ)

theorem reflectorMap_def (c0 τ θ : ℝ) (p_u : Point2D) :
    reflectorMap c0 τ θ p_u =
      point2D (reflectorMapRadius c0 τ θ p_u * Real.cos θ)
        (reflectorMapRadius c0 τ θ p_u * Real.sin θ) := by
  unfold reflectorMap; rfl

/-- Explicit $x$-coordinate formula for the Cartesian reflector map `reflectorMap`
(`\label{location1}`, Lemma 1). -/
theorem reflectorMap_x (c0 τ θ : ℝ) (p_u : Point2D) :
    pointX (reflectorMap c0 τ θ p_u) =
      (c0 ^ 2 * τ ^ 2 - ‖p_u‖ ^ 2) * Real.cos θ /
        (2 * (c0 * τ - (pointX p_u * Real.cos θ + pointY p_u * Real.sin θ))) := by
  simp [reflectorMap_def, reflectorMapRadius_def, div_mul_eq_mul_div]

/-- Explicit $y$-coordinate formula for the Cartesian reflector map `reflectorMap`. -/
theorem reflectorMap_y (c0 τ θ : ℝ) (p_u : Point2D) :
    pointY (reflectorMap c0 τ θ p_u) =
      (c0 ^ 2 * τ ^ 2 - ‖p_u‖ ^ 2) * Real.sin θ /
        (2 * (c0 * τ - (pointX p_u * Real.cos θ + pointY p_u * Real.sin θ))) := by
  simp [reflectorMap_def, reflectorMapRadius_def, div_mul_eq_mul_div]

/-- Relation $y_s = x_s \tan \theta$ for the Cartesian reflector map `reflectorMap` whenever
$\cos \theta \ne 0$ (`\label{location2}`, Lemma 1). -/
theorem reflectorMap_y_eq_x_mul_tan (c0 τ θ : ℝ) (p_u : Point2D) (hcos : Real.cos θ ≠ 0) :
    pointY (reflectorMap c0 τ θ p_u) = pointX (reflectorMap c0 τ θ p_u) * Real.tan θ := by
  rw [reflectorMap_def, pointY_point2D, pointX_point2D, Real.tan_eq_sin_div_cos, mul_assoc,
    mul_div_cancel₀ _ hcos]

/-- Agreement between the Cartesian reflector map `reflectorMap` and the polar parameterization
`reflectorPointPolar` whenever $\mathbf{p}_u = (d_{ub}\cos\phi, d_{ub}\sin\phi)$ with
$d_{ub} \ge 0$. -/
theorem reflectorMap_eq_reflectorPointPolar (c0 τ : ℝ) {d_ub : ℝ} (hd : 0 ≤ d_ub) (φ θ : ℝ) :
    reflectorMap c0 τ θ (point2D (d_ub * Real.cos φ) (d_ub * Real.sin φ)) =
      reflectorPointPolar c0 τ d_ub φ θ := by
  have hnorm : ‖point2D (d_ub * Real.cos φ) (d_ub * Real.sin φ)‖ = d_ub :=
    norm_point2D_mul_cos_sin hd φ
  have hinner :
      d_ub * Real.cos φ * Real.cos θ + d_ub * Real.sin φ * Real.sin θ =
        d_ub * Real.cos (θ - φ) := by
    rw [Real.cos_sub]
    ring
  rw [reflectorMap_def, reflectorPointPolar_def]
  simp only [reflectorMapRadius_def, reflectorRadius_def, pointX_point2D, pointY_point2D,
    hnorm, hinner]

private theorem inner_cos_sin_le_norm (p_u : Point2D) (θ : ℝ) :
    pointX p_u * Real.cos θ + pointY p_u * Real.sin θ ≤ ‖p_u‖ := by
  set x_u := pointX p_u
  set y_u := pointY p_u
  have hsq : (x_u * Real.cos θ + y_u * Real.sin θ) ^ 2 ≤ ‖p_u‖ ^ 2 := by
    rw [norm_sq_eq_pointX_sq_add_pointY_sq]
    have h1 : (x_u ^ 2 + y_u ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) -
        (x_u * Real.cos θ + y_u * Real.sin θ) ^ 2 =
        (x_u * Real.sin θ - y_u * Real.cos θ) ^ 2 := by ring
    have h2 : 0 ≤ (x_u * Real.sin θ - y_u * Real.cos θ) ^ 2 := sq_nonneg _
    have h3 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    nlinarith
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg p_u)).2

/-- The denominator of `reflectorMapRadius` is strictly positive whenever
$\lVert \mathbf{p}_u \rVert < c_0 \tau$. -/
theorem reflectorMapRadius_denom_pos {c0 τ : ℝ} (θ : ℝ) {p_u : Point2D} (hτ : ‖p_u‖ < c0 * τ) :
    0 < 2 * (c0 * τ - (pointX p_u * Real.cos θ + pointY p_u * Real.sin θ)) := by
  have h_le := inner_cos_sin_le_norm p_u θ
  linarith

/-- The radial distance `reflectorMapRadius c0 τ θ p_u` is strictly positive whenever
$\lVert \mathbf{p}_u \rVert < c_0 \tau$. -/
theorem reflectorMapRadius_pos {c0 τ : ℝ} (θ : ℝ) {p_u : Point2D} (hτ : ‖p_u‖ < c0 * τ) :
    0 < reflectorMapRadius c0 τ θ p_u := by
  rw [reflectorMapRadius_def]
  apply div_pos _ (reflectorMapRadius_denom_pos θ hτ)
  have h0 : 0 ≤ ‖p_u‖ := norm_nonneg p_u
  nlinarith

/-- The complementary distance $c_0 \tau - r$ from the mapped reflector to the user is strictly
positive whenever $\lVert \mathbf{p}_u \rVert < c_0 \tau$. -/
theorem sub_reflectorMapRadius_pos {c0 τ : ℝ} (θ : ℝ) {p_u : Point2D} (hτ : ‖p_u‖ < c0 * τ) :
    0 < c0 * τ - reflectorMapRadius c0 τ θ p_u := by
  have hden_pos := reflectorMapRadius_denom_pos θ hτ
  have h_inner_le := inner_cos_sin_le_norm p_u θ
  rw [reflectorMapRadius_def, sub_div' (ne_of_gt hden_pos)]
  apply div_pos _ hden_pos
  have h_id : c0 * τ * (2 * (c0 * τ - (pointX p_u * Real.cos θ + pointY p_u * Real.sin θ))) -
      (c0 ^ 2 * τ ^ 2 - ‖p_u‖ ^ 2) =
      (c0 * τ - ‖p_u‖) ^ 2 +
        2 * (c0 * τ) * (‖p_u‖ - (pointX p_u * Real.cos θ + pointY p_u * Real.sin θ)) := by
    ring
  rw [h_id]
  have h0 : 0 ≤ c0 * τ := le_of_lt (lt_of_le_of_lt (norm_nonneg p_u) hτ)
  have h1 : 0 < (c0 * τ - ‖p_u‖) ^ 2 := sq_pos_of_pos (sub_pos.mpr hτ)
  have h2 : 0 ≤ ‖p_u‖ - (pointX p_u * Real.cos θ + pointY p_u * Real.sin θ) :=
    sub_nonneg.mpr h_inner_le
  have h3 : 0 ≤ 2 * (c0 * τ) * (‖p_u‖ - (pointX p_u * Real.cos θ + pointY p_u * Real.sin θ)) := by
    positivity
  linarith

/-- The Euclidean norm $\lVert \mathcal{J}((\tau, \theta), \mathbf{p}_u) \rVert$ equals
`reflectorMapRadius c0 τ θ p_u` whenever $\lVert \mathbf{p}_u \rVert < c_0 \tau$. -/
theorem norm_reflectorMap {c0 τ : ℝ} (θ : ℝ) {p_u : Point2D} (hτ : ‖p_u‖ < c0 * τ) :
    ‖reflectorMap c0 τ θ p_u‖ = reflectorMapRadius c0 τ θ p_u := by
  rw [reflectorMap_def]
  exact norm_point2D_mul_cos_sin (le_of_lt (reflectorMapRadius_pos θ hτ)) θ

/-- For any user location $\mathbf{p}_u \in \mathbb{R}^2$ with
$\lVert \mathbf{p}_u \rVert < c_0 \tau$, the Cartesian reflector mapping
$\mathcal{J}((\tau, \theta), \mathbf{p}_u)$ belongs to the ToA ellipse locus $\mathcal{PE}_i$. -/
theorem reflectorMap_mem_toaEllipseLocus {c0 τ : ℝ} (θ : ℝ) {p_u : Point2D}
    (hτ : ‖p_u‖ < c0 * τ) :
    reflectorMap c0 τ θ p_u ∈ toaEllipseLocus p_u 0 c0 τ := by
  set x_u := pointX p_u
  set y_u := pointY p_u
  have hden_pos := reflectorMapRadius_denom_pos θ hτ
  set r := reflectorMapRadius c0 τ θ p_u
  have hr_eq : r * (2 * (c0 * τ - (x_u * Real.cos θ + y_u * Real.sin θ))) =
      c0 ^ 2 * τ ^ 2 - ‖p_u‖ ^ 2 := by
    rw [show r = reflectorMapRadius c0 τ θ p_u from rfl, reflectorMapRadius_def]
    exact div_mul_cancel₀ _ (ne_of_gt hden_pos)
  have hsub_pos := sub_reflectorMapRadius_pos θ hτ
  have hdist_sq : ‖reflectorMap c0 τ θ p_u - p_u‖ ^ 2 = (c0 * τ - r) ^ 2 := by
    rw [norm_sq_eq_pointX_sq_add_pointY_sq, reflectorMap_def]
    simp only [pointX_sub, pointX_point2D, pointY_sub, pointY_point2D]
    have hcos_sin : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hp_sq : x_u ^ 2 + y_u ^ 2 = ‖p_u‖ ^ 2 :=
      (norm_sq_eq_pointX_sq_add_pointY_sq p_u).symm
    calc
      (r * Real.cos θ - x_u) ^ 2 + (r * Real.sin θ - y_u) ^ 2 =
          r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) + (x_u ^ 2 + y_u ^ 2) -
            2 * r * (x_u * Real.cos θ + y_u * Real.sin θ) := by ring
      _ = r ^ 2 + ‖p_u‖ ^ 2 +
            (r * (2 * (c0 * τ - (x_u * Real.cos θ + y_u * Real.sin θ))) - 2 * r * c0 * τ) := by
        rw [hcos_sin, hp_sq]
        ring
      _ = r ^ 2 + ‖p_u‖ ^ 2 + (c0 ^ 2 * τ ^ 2 - ‖p_u‖ ^ 2 - 2 * r * c0 * τ) := by rw [hr_eq]
      _ = (c0 * τ - r) ^ 2 := by ring
  rw [mem_toaEllipseLocus_iff, sub_zero]
  have h1 : ‖reflectorMap c0 τ θ p_u - p_u‖ = c0 * τ - r := by
    rw [← Real.sqrt_sq (norm_nonneg _), hdist_sq, Real.sqrt_sq (le_of_lt hsub_pos)]
  have h2 : ‖reflectorMap c0 τ θ p_u‖ = r := norm_reflectorMap θ hτ
  linarith

/-- For any $\lVert \mathbf{p}_u \rVert < c_0 \tau$, the Cartesian reflector map
$\mathcal{J}((\tau, \theta), \mathbf{p}_u)$ belongs to the directional AoA ray locus
`aoaRayLocus 0 θ` (Lemma 1). -/
theorem reflectorMap_mem_aoaRayLocus {c0 τ : ℝ} (θ : ℝ) {p_u : Point2D}
    (hτ : ‖p_u‖ < c0 * τ) :
    reflectorMap c0 τ θ p_u ∈ aoaRayLocus 0 θ := by
  rw [mem_aoaRayLocus_iff]
  exact ⟨reflectorMapRadius c0 τ θ p_u, reflectorMapRadius_pos θ hτ, by
    rw [zero_add, reflectorMap_def]⟩

/-- For any non-vertical angle ($\cos \theta \ne 0$) and $\lVert \mathbf{p}_u \rVert < c_0 \tau$,
the Cartesian reflector map $\mathcal{J}((\tau, \theta), \mathbf{p}_u)$ belongs to the AoA line
locus $\mathcal{PL}_i$ with $\mathbf{p}_b = 0$ (Lemma 1). -/
theorem reflectorMap_mem_aoaLineLocus {c0 τ : ℝ} {θ : ℝ} (hcos : Real.cos θ ≠ 0) {p_u : Point2D}
    (hτ : ‖p_u‖ < c0 * τ) :
    reflectorMap c0 τ θ p_u ∈ aoaLineLocus 0 θ :=
  aoaRayLocus_subset_aoaLineLocus 0 hcos (reflectorMap_mem_aoaRayLocus θ hτ)

/-- The Cartesian reflector map $\mathcal{J}((\tau, \theta), \mathbf{p}_u)$ is the unique point
in the intersection $\mathcal{PE}_i \cap \mathrm{aoaRayLocus}(0, \theta)$ for arbitrary
$\mathbf{p}_u \in \mathbb{R}^2$ with $\lVert \mathbf{p}_u \rVert < c_0 \tau$ (Lemma 1). -/
theorem reflectorMap_unique_on_aoaRayLocus {c0 τ : ℝ} (θ : ℝ) {p_u : Point2D}
    (hτ : ‖p_u‖ < c0 * τ) (p : Point2D) :
    p ∈ toaEllipseLocus p_u 0 c0 τ ∩ aoaRayLocus 0 θ ↔ p = reflectorMap c0 τ θ p_u := by
  constructor
  · rintro ⟨hell, r, hr, rfl⟩
    rw [zero_add] at hell ⊢
    rw [mem_toaEllipseLocus_iff, sub_zero, norm_point2D_mul_cos_sin (le_of_lt hr)] at hell
    have hr_lt : ‖point2D (r * Real.cos θ) (r * Real.sin θ) - p_u‖ = c0 * τ - r := by linarith
    have hsq : ‖point2D (r * Real.cos θ) (r * Real.sin θ) - p_u‖ ^ 2 = (c0 * τ - r) ^ 2 := by
      rw [hr_lt]
    rw [norm_sq_eq_pointX_sq_add_pointY_sq] at hsq
    simp only [pointX_sub, pointX_point2D, pointY_sub, pointY_point2D] at hsq
    have hcos_sin : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hp_sq : pointX p_u ^ 2 + pointY p_u ^ 2 = ‖p_u‖ ^ 2 :=
      (norm_sq_eq_pointX_sq_add_pointY_sq p_u).symm
    have hlin :
        r * (2 * (c0 * τ - (pointX p_u * Real.cos θ + pointY p_u * Real.sin θ))) =
          c0 ^ 2 * τ ^ 2 - ‖p_u‖ ^ 2 := by
      have h1 :
          (r * Real.cos θ - pointX p_u) ^ 2 + (r * Real.sin θ - pointY p_u) ^ 2 =
            r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) + (pointX p_u ^ 2 + pointY p_u ^ 2) -
              2 * r * (pointX p_u * Real.cos θ + pointY p_u * Real.sin θ) := by ring
      rw [h1, hcos_sin, hp_sq] at hsq
      linarith
    have hden : 2 * (c0 * τ - (pointX p_u * Real.cos θ + pointY p_u * Real.sin θ)) ≠ 0 :=
      ne_of_gt (reflectorMapRadius_denom_pos θ hτ)
    have hr_val : r = reflectorMapRadius c0 τ θ p_u := by
      rw [reflectorMapRadius_def]
      exact eq_div_of_mul_eq hden hlin
    rw [hr_val, reflectorMap_def]
  · rintro rfl
    exact ⟨reflectorMap_mem_toaEllipseLocus θ hτ, reflectorMap_mem_aoaRayLocus θ hτ⟩

/-- The Cartesian reflector radius $\mathbf{p}_u \mapsto r(\theta, \tau, \mathbf{p}_u)$ is
Fréchet differentiable at every $\mathbf{p}_u$ with $\lVert \mathbf{p}_u \rVert < c_0 \tau$. -/
theorem differentiableAt_reflectorMapRadius {c0 τ : ℝ} (θ : ℝ) {p_u : Point2D}
    (hτ : ‖p_u‖ < c0 * τ) :
    DifferentiableAt ℝ (reflectorMapRadius c0 τ θ) p_u := by
  have hpx : Differentiable ℝ pointX :=
    (EuclideanSpace.proj (0 : Fin 2) : Point2D →L[ℝ] ℝ).differentiable
  have hpy : Differentiable ℝ pointY :=
    (EuclideanSpace.proj (1 : Fin 2) : Point2D →L[ℝ] ℝ).differentiable
  have hnorm_sq : Differentiable ℝ (fun p : Point2D ↦ ‖p‖ ^ 2) := by
    have h_eq : (fun p : Point2D ↦ ‖p‖ ^ 2) = fun p ↦ pointX p ^ 2 + pointY p ^ 2 :=
      funext fun p ↦ norm_sq_eq_pointX_sq_add_pointY_sq p
    rw [h_eq]
    fun_prop
  have hnum : DifferentiableAt ℝ (fun p : Point2D ↦ c0 ^ 2 * τ ^ 2 - ‖p‖ ^ 2) p_u :=
    (differentiableAt_const _).sub (hnorm_sq p_u)
  have hden :
      DifferentiableAt ℝ
        (fun p : Point2D ↦ 2 * (c0 * τ - (pointX p * Real.cos θ + pointY p * Real.sin θ)))
        p_u := by
    have hlin : DifferentiableAt ℝ
        (fun p : Point2D ↦ pointX p * Real.cos θ + pointY p * Real.sin θ) p_u :=
      ((hpx p_u).mul_const _).add ((hpy p_u).mul_const _)
    exact ((differentiableAt_const (c0 * τ)).sub hlin).const_mul 2
  have hden_ne : 2 * (c0 * τ - (pointX p_u * Real.cos θ + pointY p_u * Real.sin θ)) ≠ 0 :=
    ne_of_gt (reflectorMapRadius_denom_pos θ hτ)
  have hfun :
      reflectorMapRadius c0 τ θ = fun p : Point2D ↦
        (c0 ^ 2 * τ ^ 2 - ‖p‖ ^ 2) /
          (2 * (c0 * τ - (pointX p * Real.cos θ + pointY p * Real.sin θ))) :=
    funext (reflectorMapRadius_def c0 τ θ)
  have hinv :
      DifferentiableAt ℝ
        (fun p : Point2D ↦
          (2 * (c0 * τ - (pointX p * Real.cos θ + pointY p * Real.sin θ)))⁻¹)
        p_u :=
    (differentiableAt_inv hden_ne).comp p_u hden
  rw [hfun]
  simpa only [div_eq_mul_inv] using hnum.fun_mul hinv

/-- The Cartesian reflector map $\mathbf{p}_u \mapsto \mathcal{J}((\tau, \theta), \mathbf{p}_u)$
is Fréchet differentiable at every $\mathbf{p}_u$ with $\lVert \mathbf{p}_u \rVert < c_0 \tau$. -/
theorem differentiableAt_reflectorMap {c0 τ : ℝ} (θ : ℝ) {p_u : Point2D}
    (hτ : ‖p_u‖ < c0 * τ) :
    DifferentiableAt ℝ (reflectorMap c0 τ θ) p_u := by
  have hr := differentiableAt_reflectorMapRadius θ hτ
  have heq : reflectorMap c0 τ θ =
      fun p : Point2D ↦
        reflectorMapRadius c0 τ θ p • point2D (Real.cos θ) (Real.sin θ) := by
    ext p i
    fin_cases i <;> simp [reflectorMap_def]
  rw [heq]
  exact hr.smul_const _

/-! ### Appendix A: Partial derivatives and first-order reflector covariance matrix -/

/-- For any differentiable radius profile $r : \mathbb{R} \to \mathbb{R}$ with derivative $r'$ at
$\theta$, the $x$-coordinate function $\theta \mapsto r(\theta)\cos\theta$ has derivative
$r'\cos\theta - r(\theta)\sin\theta$ at $\theta$ (Eq. (37)). -/
theorem hasDerivAt_reflectorX_theta {r : ℝ → ℝ} {θ r' : ℝ} (hr : HasDerivAt r r' θ) :
    HasDerivAt (fun t ↦ r t * Real.cos t) (r' * Real.cos θ - r θ * Real.sin θ) θ := by
  convert hr.mul (Real.hasDerivAt_cos θ) using 1
  ring

/-- For any differentiable radius profile $r : \mathbb{R} \to \mathbb{R}$ with derivative $r_\tau'$
at $\tau$, the $x$-coordinate function $\tau \mapsto r(\tau)\cos\theta$ has derivative
$r_\tau'\cos\theta$ at $\tau$ (Eq. (37)). -/
theorem hasDerivAt_reflectorX_tau {r : ℝ → ℝ} {τ r_τ' : ℝ} (θ : ℝ) (hr : HasDerivAt r r_τ' τ) :
    HasDerivAt (fun t ↦ r t * Real.cos θ) (r_τ' * Real.cos θ) τ :=
  hr.mul_const (Real.cos θ)

/-- For any differentiable radius profile $r : \mathbb{R} \to \mathbb{R}$ with derivative $r'$ at
$\theta$, the $y$-coordinate function $\theta \mapsto r(\theta)\sin\theta$ has derivative
$r'\sin\theta + r(\theta)\cos\theta$ at $\theta$ (Eq. (38)). -/
theorem hasDerivAt_reflectorY_theta {r : ℝ → ℝ} {θ r' : ℝ} (hr : HasDerivAt r r' θ) :
    HasDerivAt (fun t ↦ r t * Real.sin t) (r' * Real.sin θ + r θ * Real.cos θ) θ :=
  hr.mul (Real.hasDerivAt_sin θ)

/-- For any differentiable radius profile $r : \mathbb{R} \to \mathbb{R}$ with derivative $r_\tau'$
at $\tau$, the $y$-coordinate function $\tau \mapsto r(\tau)\sin\theta$ has derivative
$r_\tau'\sin\theta$ at $\tau$ (Eq. (38)). -/
theorem hasDerivAt_reflectorY_tau {r : ℝ → ℝ} {τ r_τ' : ℝ} (θ : ℝ) (hr : HasDerivAt r r_τ' τ) :
    HasDerivAt (fun t ↦ r t * Real.sin θ) (r_τ' * Real.sin θ) τ :=
  hr.mul_const (Real.sin θ)

/-- Explicit angular partial derivative $\frac{\partial r}{\partial \theta}(\theta, \tau)$ of
`reflectorRadius c0 τ d_ub φ θ`. -/
noncomputable def reflectorRadiusDerivTheta (c0 τ d_ub φ θ : ℝ) : ℝ :=
  -((c0 ^ 2 * τ ^ 2 - d_ub ^ 2) * (2 * d_ub * Real.sin (θ - φ))) /
    (2 * (c0 * τ - d_ub * Real.cos (θ - φ))) ^ 2

theorem reflectorRadiusDerivTheta_def (c0 τ d_ub φ θ : ℝ) :
    reflectorRadiusDerivTheta c0 τ d_ub φ θ =
      -((c0 ^ 2 * τ ^ 2 - d_ub ^ 2) * (2 * d_ub * Real.sin (θ - φ))) /
        (2 * (c0 * τ - d_ub * Real.cos (θ - φ))) ^ 2 := by
  unfold reflectorRadiusDerivTheta; rfl

/-- The polar radius function $\theta \mapsto r(\theta, \tau)$ has derivative
`reflectorRadiusDerivTheta c0 τ d_ub φ θ` whenever $0 \le d_{ub} < c_0 \tau$. -/
theorem hasDerivAt_reflectorRadius_theta {c0 τ d_ub : ℝ} (hd : 0 ≤ d_ub) (hτ : d_ub < c0 * τ)
    (φ θ : ℝ) :
    HasDerivAt (fun t ↦ reflectorRadius c0 τ d_ub φ t)
      (reflectorRadiusDerivTheta c0 τ d_ub φ θ) θ := by
  have hden : 2 * (c0 * τ - d_ub * Real.cos (θ - φ)) ≠ 0 :=
    ne_of_gt (reflectorRadius_denom_pos hd hτ φ θ)
  have h1 : HasDerivAt (fun t ↦ t - φ) 1 θ := (hasDerivAt_id θ).sub_const φ
  have h2 : HasDerivAt (fun t ↦ Real.cos (t - φ)) (-Real.sin (θ - φ)) θ := by
    convert h1.cos using 1
    ring
  have h3 : HasDerivAt (fun t ↦ 2 * (c0 * τ - d_ub * Real.cos (t - φ)))
      (2 * d_ub * Real.sin (θ - φ)) θ := by
    convert ((hasDerivAt_const θ (c0 * τ)).sub (h2.const_mul d_ub)).const_mul 2 using 1
    ring
  have h4 := (hasDerivAt_const θ (c0 ^ 2 * τ ^ 2 - d_ub ^ 2)).div h3 hden
  rw [reflectorRadiusDerivTheta_def]
  convert h4 using 1
  · rfl
  · ring

/-- Explicit time-delay partial derivative $\frac{\partial r}{\partial \tau}(\theta, \tau)$ of
`reflectorRadius c0 τ d_ub φ θ`. -/
noncomputable def reflectorRadiusDerivTau (c0 τ d_ub φ θ : ℝ) : ℝ :=
  (2 * c0 ^ 2 * τ * (2 * (c0 * τ - d_ub * Real.cos (θ - φ))) -
      (c0 ^ 2 * τ ^ 2 - d_ub ^ 2) * (2 * c0)) /
    (2 * (c0 * τ - d_ub * Real.cos (θ - φ))) ^ 2

theorem reflectorRadiusDerivTau_def (c0 τ d_ub φ θ : ℝ) :
    reflectorRadiusDerivTau c0 τ d_ub φ θ =
      (2 * c0 ^ 2 * τ * (2 * (c0 * τ - d_ub * Real.cos (θ - φ))) -
          (c0 ^ 2 * τ ^ 2 - d_ub ^ 2) * (2 * c0)) /
        (2 * (c0 * τ - d_ub * Real.cos (θ - φ))) ^ 2 := by
  unfold reflectorRadiusDerivTau; rfl

/-- The polar radius function $\tau \mapsto r(\theta, \tau)$ has derivative
`reflectorRadiusDerivTau c0 τ d_ub φ θ` whenever $0 \le d_{ub} < c_0 \tau$. -/
theorem hasDerivAt_reflectorRadius_tau {c0 τ d_ub : ℝ} (hd : 0 ≤ d_ub) (hτ : d_ub < c0 * τ)
    (φ θ : ℝ) :
    HasDerivAt (fun t ↦ reflectorRadius c0 t d_ub φ θ)
      (reflectorRadiusDerivTau c0 τ d_ub φ θ) τ := by
  have hden : 2 * (c0 * τ - d_ub * Real.cos (θ - φ)) ≠ 0 :=
    ne_of_gt (reflectorRadius_denom_pos hd hτ φ θ)
  have hnum : HasDerivAt (fun t ↦ c0 ^ 2 * t ^ 2 - d_ub ^ 2) (2 * c0 ^ 2 * τ) τ := by
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * τ) τ := by
      convert (hasDerivAt_id τ).mul (hasDerivAt_id τ) using 1
      · ext t
        exact sq t
      · dsimp only [id]
        ring
    convert (hpow.const_mul (c0 ^ 2)).sub_const (d_ub ^ 2) using 1
    ring
  have hden_deriv : HasDerivAt (fun t ↦ 2 * (c0 * t - d_ub * Real.cos (θ - φ))) (2 * c0) τ := by
    have hlin : HasDerivAt (fun t ↦ c0 * t - d_ub * Real.cos (θ - φ)) c0 τ := by
      convert ((hasDerivAt_id τ).const_mul c0).sub_const (d_ub * Real.cos (θ - φ)) using 1
      · rfl
      · ring
    exact hlin.const_mul 2
  have hdiv := hnum.div hden_deriv hden
  rw [reflectorRadiusDerivTau_def]
  exact hdiv

/-- Whenever $c_0 > 0$ and $0 \le d_{ub} < c_0 \tau$, the time-delay partial derivative
$\frac{\partial r}{\partial \tau}(\theta, \tau)$ is strictly positive. -/
theorem reflectorRadiusDerivTau_pos {c0 τ d_ub : ℝ} (hc0 : 0 < c0) (hd : 0 ≤ d_ub)
    (hτ : d_ub < c0 * τ) (φ θ : ℝ) :
    0 < reflectorRadiusDerivTau c0 τ d_ub φ θ := by
  rw [reflectorRadiusDerivTau_def]
  have hden_pos := reflectorRadius_denom_pos hd hτ φ θ
  apply div_pos _ (sq_pos_of_pos hden_pos)
  have hnum_id :
      2 * c0 ^ 2 * τ * (2 * (c0 * τ - d_ub * Real.cos (θ - φ))) -
          (c0 ^ 2 * τ ^ 2 - d_ub ^ 2) * (2 * c0) =
        2 * c0 * ((c0 * τ - d_ub * Real.cos (θ - φ)) ^ 2 +
          (d_ub * Real.sin (θ - φ)) ^ 2) := by
    have hcs := Real.cos_sq_add_sin_sq (θ - φ)
    calc
      2 * c0 ^ 2 * τ * (2 * (c0 * τ - d_ub * Real.cos (θ - φ))) -
          (c0 ^ 2 * τ ^ 2 - d_ub ^ 2) * (2 * c0) =
          2 * c0 * (c0 ^ 2 * τ ^ 2 - 2 * c0 * τ * d_ub * Real.cos (θ - φ) +
            d_ub ^ 2 * (Real.cos (θ - φ) ^ 2 + Real.sin (θ - φ) ^ 2)) := by
        rw [hcs]
        ring
      _ = 2 * c0 * ((c0 * τ - d_ub * Real.cos (θ - φ)) ^ 2 +
          (d_ub * Real.sin (θ - φ)) ^ 2) := by ring
  rw [hnum_id]
  have hrad : 0 < c0 * τ - d_ub * Real.cos (θ - φ) := by linarith
  have hsq1 : 0 < (c0 * τ - d_ub * Real.cos (θ - φ)) ^ 2 := sq_pos_of_pos hrad
  have hsq2 : 0 ≤ (d_ub * Real.sin (θ - φ)) ^ 2 := sq_nonneg _
  positivity

/-- Chain-rule $\theta$-derivative of the reflector $x$-coordinate $x_s(\theta, \tau) =
r(\theta, \tau)\cos\theta$ at $(\theta, \tau)$ when $0 \le d_{ub} < c_0 \tau$ (Eq. (37)). -/
theorem hasDerivAt_reflectorPointPolar_x_theta {c0 τ d_ub : ℝ} (hd : 0 ≤ d_ub)
    (hτ : d_ub < c0 * τ) (φ θ : ℝ) :
    HasDerivAt (fun t ↦ pointX (reflectorPointPolar c0 τ d_ub φ t))
      (reflectorRadiusDerivTheta c0 τ d_ub φ θ * Real.cos θ -
        reflectorRadius c0 τ d_ub φ θ * Real.sin θ) θ := by
  have hfun : (fun t ↦ pointX (reflectorPointPolar c0 τ d_ub φ t)) =
      fun t ↦ reflectorRadius c0 τ d_ub φ t * Real.cos t := by
    ext t
    rw [reflectorPointPolar_def, pointX_point2D]
  rw [hfun]
  exact hasDerivAt_reflectorX_theta (hasDerivAt_reflectorRadius_theta hd hτ φ θ)

/-- Chain-rule $\tau$-derivative of the reflector $x$-coordinate $x_s(\theta, \tau) =
r(\theta, \tau)\cos\theta$ at $(\theta, \tau)$ when $0 \le d_{ub} < c_0 \tau$ (Eq. (37)). -/
theorem hasDerivAt_reflectorPointPolar_x_tau {c0 τ d_ub : ℝ} (hd : 0 ≤ d_ub)
    (hτ : d_ub < c0 * τ) (φ θ : ℝ) :
    HasDerivAt (fun t ↦ pointX (reflectorPointPolar c0 t d_ub φ θ))
      (reflectorRadiusDerivTau c0 τ d_ub φ θ * Real.cos θ) τ := by
  have hfun : (fun t ↦ pointX (reflectorPointPolar c0 t d_ub φ θ)) =
      fun t ↦ reflectorRadius c0 t d_ub φ θ * Real.cos θ := by
    ext t; rw [reflectorPointPolar_def, pointX_point2D]
  rw [hfun]
  exact hasDerivAt_reflectorX_tau θ (hasDerivAt_reflectorRadius_tau hd hτ φ θ)

/-- Chain-rule $\theta$-derivative of the reflector $y$-coordinate $y_s(\theta, \tau) =
r(\theta, \tau)\sin\theta$ at $(\theta, \tau)$ when $0 \le d_{ub} < c_0 \tau$ (Eq. (38)). -/
theorem hasDerivAt_reflectorPointPolar_y_theta {c0 τ d_ub : ℝ} (hd : 0 ≤ d_ub)
    (hτ : d_ub < c0 * τ) (φ θ : ℝ) :
    HasDerivAt (fun t ↦ pointY (reflectorPointPolar c0 τ d_ub φ t))
      (reflectorRadiusDerivTheta c0 τ d_ub φ θ * Real.sin θ +
        reflectorRadius c0 τ d_ub φ θ * Real.cos θ) θ := by
  have hfun : (fun t ↦ pointY (reflectorPointPolar c0 τ d_ub φ t)) =
      fun t ↦ reflectorRadius c0 τ d_ub φ t * Real.sin t := by
    ext t; rw [reflectorPointPolar_def, pointY_point2D]
  rw [hfun]
  exact hasDerivAt_reflectorY_theta (hasDerivAt_reflectorRadius_theta hd hτ φ θ)

/-- Chain-rule $\tau$-derivative of the reflector $y$-coordinate $y_s(\theta, \tau) =
r(\theta, \tau)\sin\theta$ at $(\theta, \tau)$ when $0 \le d_{ub} < c_0 \tau$ (Eq. (38)). -/
theorem hasDerivAt_reflectorPointPolar_y_tau {c0 τ d_ub : ℝ} (hd : 0 ≤ d_ub)
    (hτ : d_ub < c0 * τ) (φ θ : ℝ) :
    HasDerivAt (fun t ↦ pointY (reflectorPointPolar c0 t d_ub φ θ))
      (reflectorRadiusDerivTau c0 τ d_ub φ θ * Real.sin θ) τ := by
  have hfun : (fun t ↦ pointY (reflectorPointPolar c0 t d_ub φ θ)) =
      fun t ↦ reflectorRadius c0 t d_ub φ θ * Real.sin θ := by
    ext t; rw [reflectorPointPolar_def, pointY_point2D]
  rw [hfun]
  exact hasDerivAt_reflectorY_tau θ (hasDerivAt_reflectorRadius_tau hd hτ φ θ)

/-- First-order linearized perturbation $\Delta x_s = (\frac{\partial r}{\partial \theta}\cos\theta
- r\sin\theta)\Delta\theta + \frac{\partial r}{\partial \tau}\cos\theta\,\Delta\tau$ of the
reflector $x$-coordinate (Eq. (37)). -/
noncomputable def deltaReflectorX (r dr_dθ dr_dτ θ Δθ Δτ : ℝ) : ℝ :=
  (dr_dθ * Real.cos θ - r * Real.sin θ) * Δθ + dr_dτ * Real.cos θ * Δτ

theorem deltaReflectorX_def (r dr_dθ dr_dτ θ Δθ Δτ : ℝ) :
    deltaReflectorX r dr_dθ dr_dτ θ Δθ Δτ =
      (dr_dθ * Real.cos θ - r * Real.sin θ) * Δθ + dr_dτ * Real.cos θ * Δτ := by
  unfold deltaReflectorX; rfl

/-- First-order linearized perturbation $\Delta y_s = (\frac{\partial r}{\partial \theta}\sin\theta
+ r\cos\theta)\Delta\theta + \frac{\partial r}{\partial \tau}\sin\theta\,\Delta\tau$ of the
reflector $y$-coordinate (Eq. (38)). -/
noncomputable def deltaReflectorY (r dr_dθ dr_dτ θ Δθ Δτ : ℝ) : ℝ :=
  (dr_dθ * Real.sin θ + r * Real.cos θ) * Δθ + dr_dτ * Real.sin θ * Δτ

theorem deltaReflectorY_def (r dr_dθ dr_dτ θ Δθ Δτ : ℝ) :
    deltaReflectorY r dr_dθ dr_dτ θ Δθ Δτ =
      (dr_dθ * Real.sin θ + r * Real.cos θ) * Δθ + dr_dτ * Real.sin θ * Δτ := by
  unfold deltaReflectorY; rfl

@[simp] theorem deltaReflectorX_zero (r dr_dθ dr_dτ θ : ℝ) :
    deltaReflectorX r dr_dθ dr_dτ θ 0 0 = 0 := by simp [deltaReflectorX_def]

@[simp] theorem deltaReflectorY_zero (r dr_dθ dr_dτ θ : ℝ) :
    deltaReflectorY r dr_dθ dr_dτ θ 0 0 = 0 := by simp [deltaReflectorY_def]

/-- First-order variance $\sigma_{x_s}^2 = \left(\frac{\partial r}{\partial \theta}\cos\theta -
r\sin\theta\right)^2 \sigma_\theta^2 + \left(\frac{\partial r}{\partial \tau}\cos\theta\right)^2
\sigma_\tau^2$ of the reflector $x$-coordinate (Appendix A, Eq. (39)). -/
noncomputable def reflectorVarX (r dr_dθ dr_dτ θ σ_θ_sq σ_τ_sq : ℝ) : ℝ :=
  (dr_dθ * Real.cos θ - r * Real.sin θ) ^ 2 * σ_θ_sq + (dr_dτ * Real.cos θ) ^ 2 * σ_τ_sq

theorem reflectorVarX_def (r dr_dθ dr_dτ θ σ_θ_sq σ_τ_sq : ℝ) :
    reflectorVarX r dr_dθ dr_dτ θ σ_θ_sq σ_τ_sq =
      (dr_dθ * Real.cos θ - r * Real.sin θ) ^ 2 * σ_θ_sq +
        (dr_dτ * Real.cos θ) ^ 2 * σ_τ_sq := by
  unfold reflectorVarX; rfl

/-- First-order variance $\sigma_{y_s}^2 = \left(\frac{\partial r}{\partial \theta}\sin\theta +
r\cos\theta\right)^2 \sigma_\theta^2 + \left(\frac{\partial r}{\partial \tau}\sin\theta\right)^2
\sigma_\tau^2$ of the reflector $y$-coordinate (Appendix A, Eq. (40)). -/
noncomputable def reflectorVarY (r dr_dθ dr_dτ θ σ_θ_sq σ_τ_sq : ℝ) : ℝ :=
  (dr_dθ * Real.sin θ + r * Real.cos θ) ^ 2 * σ_θ_sq + (dr_dτ * Real.sin θ) ^ 2 * σ_τ_sq

theorem reflectorVarY_def (r dr_dθ dr_dτ θ σ_θ_sq σ_τ_sq : ℝ) :
    reflectorVarY r dr_dθ dr_dτ θ σ_θ_sq σ_τ_sq =
      (dr_dθ * Real.sin θ + r * Real.cos θ) ^ 2 * σ_θ_sq +
        (dr_dτ * Real.sin θ) ^ 2 * σ_τ_sq := by
  unfold reflectorVarY; rfl

/-- Exact first-order cross-covariance $\sigma_{x_s y_s} = \mathbb{E}[\Delta x_s \Delta y_s]$ for
uncorrelated zero-mean angle and delay perturbations ($\sigma_{\theta,\tau} = 0$). -/
noncomputable def reflectorCovXY (r dr_dθ dr_dτ θ σ_θ_sq σ_τ_sq : ℝ) : ℝ :=
  (dr_dθ * Real.cos θ - r * Real.sin θ) * (dr_dθ * Real.sin θ + r * Real.cos θ) * σ_θ_sq +
    (dr_dτ * Real.cos θ) * (dr_dτ * Real.sin θ) * σ_τ_sq

theorem reflectorCovXY_def (r dr_dθ dr_dτ θ σ_θ_sq σ_τ_sq : ℝ) :
    reflectorCovXY r dr_dθ dr_dτ θ σ_θ_sq σ_τ_sq =
      (dr_dθ * Real.cos θ - r * Real.sin θ) * (dr_dθ * Real.sin θ + r * Real.cos θ) * σ_θ_sq +
        (dr_dτ * Real.cos θ) * (dr_dτ * Real.sin θ) * σ_τ_sq := by
  unfold reflectorCovXY; rfl

/-- Exact double-angle trigonometric form of the cross-covariance $\sigma_{x_s y_s}$:
$$\sigma_{x_s y_s} = \left(\frac{1}{2}\left(\left(\frac{\partial r}{\partial \theta}\right)^2 -
r^2\right)\sin(2\theta) + \frac{\partial r}{\partial \theta} r \cos(2\theta)\right)\sigma_\theta^2
+ \frac{1}{2}\left(\frac{\partial r}{\partial \tau}\right)^2 \sin(2\theta)\sigma_\tau^2.$$ -/
theorem reflectorCovXY_eq_trig (r dr_dθ dr_dτ θ σ_θ_sq σ_τ_sq : ℝ) :
    reflectorCovXY r dr_dθ dr_dτ θ σ_θ_sq σ_τ_sq =
      (1 / 2 * (dr_dθ ^ 2 - r ^ 2) * Real.sin (2 * θ) + dr_dθ * r * Real.cos (2 * θ)) * σ_θ_sq +
        1 / 2 * dr_dτ ^ 2 * Real.sin (2 * θ) * σ_τ_sq := by
  rw [reflectorCovXY_def, Real.sin_two_mul, Real.cos_two_mul']
  ring

/-- The literal expression printed in Eq. (41) of Appendix A (`main.tex:910-911`) for
$\sigma_{\theta,\tau} = 0$, which omits the factor $\sin(2\theta)$ multiplying
$\frac{1}{2}\left(\left(\frac{\partial r}{\partial \theta}\right)^2 - r^2\right)$. -/
noncomputable def printedReflectorCovXY (r dr_dθ dr_dτ θ σ_θ_sq σ_τ_sq : ℝ) : ℝ :=
  (1 / 2 * (dr_dθ ^ 2 - r ^ 2) + dr_dθ * r * Real.cos (2 * θ)) * σ_θ_sq +
    1 / 2 * dr_dτ ^ 2 * Real.sin (2 * θ) * σ_τ_sq

theorem printedReflectorCovXY_def (r dr_dθ dr_dτ θ σ_θ_sq σ_τ_sq : ℝ) :
    printedReflectorCovXY r dr_dθ dr_dτ θ σ_θ_sq σ_τ_sq =
      (1 / 2 * (dr_dθ ^ 2 - r ^ 2) + dr_dθ * r * Real.cos (2 * θ)) * σ_θ_sq +
        1 / 2 * dr_dτ ^ 2 * Real.sin (2 * θ) * σ_τ_sq := by
  unfold printedReflectorCovXY; rfl

/-- Counterexample showing that the printed formula `printedReflectorCovXY` in Appendix A, Eq. (41)
(`main.tex:910-911`) differs from the true cross-covariance `reflectorCovXY` at $\theta = 0$ on a
genuine reflector configuration ($c_0 = 1, \tau = 2, d_{ub} = 1, \phi = 0, \sigma_\theta^2 = 1,
\sigma_\tau^2 = 1$), where $r(0, 2) = 3/2 > 0$ and $\frac{\partial r}{\partial \theta}(0, 2) = 0$.
-/
theorem printedReflectorCovXY_counterexample :
    let r := reflectorRadius 1 2 1 0 0
    let dr_dθ := reflectorRadiusDerivTheta 1 2 1 0 0
    let dr_dτ := reflectorRadiusDerivTau 1 2 1 0 0
    reflectorCovXY r dr_dθ dr_dτ 0 1 1 = 0 ∧
      printedReflectorCovXY r dr_dθ dr_dτ 0 1 1 = -(9 / 8 : ℝ) ∧
      reflectorCovXY r dr_dθ dr_dτ 0 1 1 ≠ printedReflectorCovXY r dr_dθ dr_dτ 0 1 1 := by
  dsimp only
  have hr : reflectorRadius 1 2 1 0 0 = 3 / 2 := by
    norm_num [reflectorRadius]
  have hdr_θ : reflectorRadiusDerivTheta 1 2 1 0 0 = 0 := by
    norm_num [reflectorRadiusDerivTheta]
  have hdr_τ : reflectorRadiusDerivTau 1 2 1 0 0 = 1 / 2 := by
    norm_num [reflectorRadiusDerivTau]
  rw [hr, hdr_θ, hdr_τ]
  refine ⟨?_, ?_, ?_⟩
  · norm_num [reflectorCovXY]
  · norm_num [printedReflectorCovXY]
  · norm_num [reflectorCovXY, printedReflectorCovXY]

/-- Exact bilinear trigonometric expansion of the product $\Delta x_s \Delta y_s$ from Eqs.
(37)–(38) (`main.tex:893-898`). Note that in Appendix A, Eq. (41) (`main.tex:912`), the printed
cross-term multiplying $\sigma_{\theta,\tau}$ (which vanishes when $\Delta\theta$ and $\Delta\tau$
are uncorrelated) also contains a typographical error (writing $\frac{1}{2}\frac{\partial^2 r}
{\partial \theta \partial \tau}\sin(2\theta) + \frac{\partial r}{\partial \tau}r\cos^2\theta -
\frac{\partial r}{\partial \theta}r\sin^2\theta$ instead of the true $\Delta\theta \Delta\tau$
coefficient $\frac{\partial r}{\partial \theta}\frac{\partial r}{\partial \tau}\sin(2\theta) +
r\frac{\partial r}{\partial \tau}\cos(2\theta)$). -/
theorem deltaReflectorX_mul_deltaReflectorY_trig (r dr_dθ dr_dτ θ Δθ Δτ : ℝ) :
    deltaReflectorX r dr_dθ dr_dτ θ Δθ Δτ * deltaReflectorY r dr_dθ dr_dτ θ Δθ Δτ =
      (1 / 2 * (dr_dθ ^ 2 - r ^ 2) * Real.sin (2 * θ) + dr_dθ * r * Real.cos (2 * θ)) *
          Δθ ^ 2 +
        1 / 2 * dr_dτ ^ 2 * Real.sin (2 * θ) * Δτ ^ 2 +
        (dr_dθ * dr_dτ * Real.sin (2 * θ) + r * dr_dτ * Real.cos (2 * θ)) * (Δθ * Δτ) := by
  rw [deltaReflectorX_def, deltaReflectorY_def, Real.sin_two_mul, Real.cos_two_mul']
  ring

section AppendixAExpectations

open MeasureTheory ProbabilityTheory

private theorem integral_linear_perturbation {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] (a b : ℝ) {Δθ Δτ : Ω → ℝ}
    (hΔθ_lp : MemLp Δθ 2 volume) (hΔτ_lp : MemLp Δτ 2 volume)
    (hΔθ_mean : (∫ ω, Δθ ω) = 0) (hΔτ_mean : (∫ ω, Δτ ω) = 0) :
    (∫ ω, a * Δθ ω + b * Δτ ω) = 0 := by
  have h1 : Integrable (fun ω ↦ a * Δθ ω) volume := (hΔθ_lp.integrable one_le_two).const_mul a
  have h2 : Integrable (fun ω ↦ b * Δτ ω) volume := (hΔτ_lp.integrable one_le_two).const_mul b
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul, hΔθ_mean, hΔτ_mean,
    mul_zero, mul_zero, zero_add]

private theorem integral_bilinear_perturbation {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] (c₁ c₂ c₃ : ℝ) {Δθ Δτ : Ω → ℝ}
    (hΔθ_meas : Measurable Δθ) (hΔτ_meas : Measurable Δτ)
    (h_indep : IndepFun Δθ Δτ volume)
    (hΔθ_lp : MemLp Δθ 2 volume) (hΔτ_lp : MemLp Δτ 2 volume)
    (hΔθ_mean : (∫ ω, Δθ ω) = 0) (hΔτ_mean : (∫ ω, Δτ ω) = 0) :
    (∫ ω, c₁ * Δθ ω ^ 2 + c₂ * (Δθ ω * Δτ ω) + c₃ * Δτ ω ^ 2) =
      c₁ * (∫ ω, Δθ ω ^ 2) + c₃ * (∫ ω, Δτ ω ^ 2) := by
  have h1 : Integrable Δθ volume := hΔθ_lp.integrable one_le_two
  have h2 : Integrable Δτ volume := hΔτ_lp.integrable one_le_two
  have h1_sq : Integrable (fun ω ↦ c₁ * Δθ ω ^ 2) volume := hΔθ_lp.integrable_sq.const_mul c₁
  have h12 : Integrable (fun ω ↦ c₂ * (Δθ ω * Δτ ω)) volume :=
    (h_indep.integrable_mul h1 h2).const_mul c₂
  have h2_sq : Integrable (fun ω ↦ c₃ * Δτ ω ^ 2) volume := hΔτ_lp.integrable_sq.const_mul c₃
  have h12_exp : (∫ ω, Δθ ω * Δτ ω) = 0 := by
    rw [h_indep.integral_fun_mul_eq_mul_integral hΔθ_meas.aestronglyMeasurable
      hΔτ_meas.aestronglyMeasurable, hΔθ_mean, hΔτ_mean, mul_zero]
  rw [integral_add (f := fun ω ↦ c₁ * Δθ ω ^ 2 + c₂ * (Δθ ω * Δτ ω))
    (g := fun ω ↦ c₃ * Δτ ω ^ 2) (h1_sq.add h12) h2_sq,
    integral_add (f := fun ω ↦ c₁ * Δθ ω ^ 2) (g := fun ω ↦ c₂ * (Δθ ω * Δτ ω)) h1_sq h12,
    integral_const_mul, integral_const_mul, integral_const_mul, h12_exp, mul_zero, add_zero]

/-- Expectation of the linearized $x$-coordinate perturbation $\Delta x_s$ vanishes when
$\Delta\theta$ and $\Delta\tau$ have zero mean (`main.tex:900`). -/
theorem integral_deltaReflectorX {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] (r dr_dθ dr_dτ θ : ℝ) {Δθ Δτ : Ω → ℝ}
    (hΔθ_lp : MemLp Δθ 2 volume) (hΔτ_lp : MemLp Δτ 2 volume)
    (hΔθ_mean : (∫ ω, Δθ ω) = 0) (hΔτ_mean : (∫ ω, Δτ ω) = 0) :
    (∫ ω, deltaReflectorX r dr_dθ dr_dτ θ (Δθ ω) (Δτ ω)) = 0 := by
  simp_rw [deltaReflectorX_def]
  exact integral_linear_perturbation _ _ hΔθ_lp hΔτ_lp hΔθ_mean hΔτ_mean

/-- Expectation of the linearized $y$-coordinate perturbation $\Delta y_s$ vanishes when
$\Delta\theta$ and $\Delta\tau$ have zero mean (`main.tex:900`). -/
theorem integral_deltaReflectorY {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] (r dr_dθ dr_dτ θ : ℝ) {Δθ Δτ : Ω → ℝ}
    (hΔθ_lp : MemLp Δθ 2 volume) (hΔτ_lp : MemLp Δτ 2 volume)
    (hΔθ_mean : (∫ ω, Δθ ω) = 0) (hΔτ_mean : (∫ ω, Δτ ω) = 0) :
    (∫ ω, deltaReflectorY r dr_dθ dr_dτ θ (Δθ ω) (Δτ ω)) = 0 := by
  simp_rw [deltaReflectorY_def]
  exact integral_linear_perturbation _ _ hΔθ_lp hΔτ_lp hΔθ_mean hΔτ_mean

/-- Probabilistic derivation of Appendix A, Eq. (39) (`main.tex:903`): for independent zero-mean
square-integrable perturbations $\Delta\theta$ and $\Delta\tau$,
$\mathbb{E}[\Delta x_s^2] = \sigma_{x_s}^2$. -/
theorem integral_deltaReflectorX_sq {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] (r dr_dθ dr_dτ θ : ℝ) {Δθ Δτ : Ω → ℝ}
    (hΔθ_meas : Measurable Δθ) (hΔτ_meas : Measurable Δτ)
    (h_indep : IndepFun Δθ Δτ volume)
    (hΔθ_lp : MemLp Δθ 2 volume) (hΔτ_lp : MemLp Δτ 2 volume)
    (hΔθ_mean : (∫ ω, Δθ ω) = 0) (hΔτ_mean : (∫ ω, Δτ ω) = 0) :
    (∫ ω, deltaReflectorX r dr_dθ dr_dτ θ (Δθ ω) (Δτ ω) ^ 2) =
      reflectorVarX r dr_dθ dr_dτ θ (∫ ω, Δθ ω ^ 2) (∫ ω, Δτ ω ^ 2) := by
  set a : ℝ := dr_dθ * Real.cos θ - r * Real.sin θ
  set b : ℝ := dr_dτ * Real.cos θ
  have h_eq : (fun ω ↦ deltaReflectorX r dr_dθ dr_dτ θ (Δθ ω) (Δτ ω) ^ 2) =
      fun ω ↦ a ^ 2 * Δθ ω ^ 2 + 2 * a * b * (Δθ ω * Δτ ω) + b ^ 2 * Δτ ω ^ 2 := by
    ext ω; rw [deltaReflectorX_def]; change (a * Δθ ω + b * Δτ ω) ^ 2 = _; ring
  rw [h_eq, reflectorVarX_def]
  exact integral_bilinear_perturbation (a ^ 2) (2 * a * b) (b ^ 2)
    hΔθ_meas hΔτ_meas h_indep hΔθ_lp hΔτ_lp hΔθ_mean hΔτ_mean

/-- Probabilistic derivation of Appendix A, Eq. (40) (`main.tex:904`): for independent zero-mean
square-integrable perturbations $\Delta\theta$ and $\Delta\tau$,
$\mathbb{E}[\Delta y_s^2] = \sigma_{y_s}^2$. -/
theorem integral_deltaReflectorY_sq {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] (r dr_dθ dr_dτ θ : ℝ) {Δθ Δτ : Ω → ℝ}
    (hΔθ_meas : Measurable Δθ) (hΔτ_meas : Measurable Δτ)
    (h_indep : IndepFun Δθ Δτ volume)
    (hΔθ_lp : MemLp Δθ 2 volume) (hΔτ_lp : MemLp Δτ 2 volume)
    (hΔθ_mean : (∫ ω, Δθ ω) = 0) (hΔτ_mean : (∫ ω, Δτ ω) = 0) :
    (∫ ω, deltaReflectorY r dr_dθ dr_dτ θ (Δθ ω) (Δτ ω) ^ 2) =
      reflectorVarY r dr_dθ dr_dτ θ (∫ ω, Δθ ω ^ 2) (∫ ω, Δτ ω ^ 2) := by
  set c : ℝ := dr_dθ * Real.sin θ + r * Real.cos θ
  set d : ℝ := dr_dτ * Real.sin θ
  have h_eq : (fun ω ↦ deltaReflectorY r dr_dθ dr_dτ θ (Δθ ω) (Δτ ω) ^ 2) =
      fun ω ↦ c ^ 2 * Δθ ω ^ 2 + 2 * c * d * (Δθ ω * Δτ ω) + d ^ 2 * Δτ ω ^ 2 := by
    ext ω; rw [deltaReflectorY_def]; change (c * Δθ ω + d * Δτ ω) ^ 2 = _; ring
  rw [h_eq, reflectorVarY_def]
  exact integral_bilinear_perturbation (c ^ 2) (2 * c * d) (d ^ 2)
    hΔθ_meas hΔτ_meas h_indep hΔθ_lp hΔτ_lp hΔθ_mean hΔτ_mean

/-- Probabilistic derivation of Appendix A, Eq. (41) (`main.tex:907-915`): for independent
zero-mean square-integrable perturbations $\Delta\theta$ and $\Delta\tau$,
$\mathbb{E}[\Delta x_s \Delta y_s] = \sigma_{x_s y_s}$. -/
theorem integral_deltaReflectorX_mul_deltaReflectorY {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] (r dr_dθ dr_dτ θ : ℝ) {Δθ Δτ : Ω → ℝ}
    (hΔθ_meas : Measurable Δθ) (hΔτ_meas : Measurable Δτ)
    (h_indep : IndepFun Δθ Δτ volume)
    (hΔθ_lp : MemLp Δθ 2 volume) (hΔτ_lp : MemLp Δτ 2 volume)
    (hΔθ_mean : (∫ ω, Δθ ω) = 0) (hΔτ_mean : (∫ ω, Δτ ω) = 0) :
    (∫ ω, deltaReflectorX r dr_dθ dr_dτ θ (Δθ ω) (Δτ ω) *
        deltaReflectorY r dr_dθ dr_dτ θ (Δθ ω) (Δτ ω)) =
      reflectorCovXY r dr_dθ dr_dτ θ (∫ ω, Δθ ω ^ 2) (∫ ω, Δτ ω ^ 2) := by
  set a : ℝ := dr_dθ * Real.cos θ - r * Real.sin θ
  set b : ℝ := dr_dτ * Real.cos θ
  set c : ℝ := dr_dθ * Real.sin θ + r * Real.cos θ
  set d : ℝ := dr_dτ * Real.sin θ
  have h_eq :
      (fun ω ↦ deltaReflectorX r dr_dθ dr_dτ θ (Δθ ω) (Δτ ω) *
          deltaReflectorY r dr_dθ dr_dτ θ (Δθ ω) (Δτ ω)) =
        fun ω ↦ (a * c) * Δθ ω ^ 2 + (a * d + b * c) * (Δθ ω * Δτ ω) + (b * d) * Δτ ω ^ 2 := by
    ext ω; rw [deltaReflectorX_def, deltaReflectorY_def]
    change (a * Δθ ω + b * Δτ ω) * (c * Δθ ω + d * Δτ ω) = _; ring
  rw [h_eq, reflectorCovXY_def]
  exact integral_bilinear_perturbation (a * c) (a * d + b * c) (b * d)
    hΔθ_meas hΔτ_meas h_indep hΔθ_lp hΔτ_lp hΔθ_mean hΔτ_mean

end AppendixAExpectations

/-- The $2 \times 2$ reflector position covariance matrix $\mathbf{V}_s = \begin{bmatrix}
\sigma_{x_s}^2 & \sigma_{x_s y_s} \\ \sigma_{y_s x_s} & \sigma_{y_s}^2 \end{bmatrix}$ from
Appendix A, Eq. (42). -/
noncomputable def reflectorCovMatrix (r dr_dθ dr_dτ θ σ_θ_sq σ_τ_sq : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => reflectorVarX r dr_dθ dr_dτ θ σ_θ_sq σ_τ_sq
    | 0, 1 => reflectorCovXY r dr_dθ dr_dτ θ σ_θ_sq σ_τ_sq
    | 1, 0 => reflectorCovXY r dr_dθ dr_dτ θ σ_θ_sq σ_τ_sq
    | 1, 1 => reflectorVarY r dr_dθ dr_dτ θ σ_θ_sq σ_τ_sq

theorem reflectorCovMatrix_def (r dr_dθ dr_dτ θ σ_θ_sq σ_τ_sq : ℝ) :
    reflectorCovMatrix r dr_dθ dr_dτ θ σ_θ_sq σ_τ_sq =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => reflectorVarX r dr_dθ dr_dτ θ σ_θ_sq σ_τ_sq
        | 0, 1 => reflectorCovXY r dr_dθ dr_dτ θ σ_θ_sq σ_τ_sq
        | 1, 0 => reflectorCovXY r dr_dθ dr_dτ θ σ_θ_sq σ_τ_sq
        | 1, 1 => reflectorVarY r dr_dθ dr_dτ θ σ_θ_sq σ_τ_sq := by unfold reflectorCovMatrix; rfl

@[simp] theorem reflectorCovMatrix_apply_00 (r dr_dθ dr_dτ θ σ_θ_sq σ_τ_sq : ℝ) :
    reflectorCovMatrix r dr_dθ dr_dτ θ σ_θ_sq σ_τ_sq 0 0 =
      reflectorVarX r dr_dθ dr_dτ θ σ_θ_sq σ_τ_sq := by unfold reflectorCovMatrix; rfl

@[simp] theorem reflectorCovMatrix_apply_01 (r dr_dθ dr_dτ θ σ_θ_sq σ_τ_sq : ℝ) :
    reflectorCovMatrix r dr_dθ dr_dτ θ σ_θ_sq σ_τ_sq 0 1 =
      reflectorCovXY r dr_dθ dr_dτ θ σ_θ_sq σ_τ_sq := by unfold reflectorCovMatrix; rfl

@[simp] theorem reflectorCovMatrix_apply_10 (r dr_dθ dr_dτ θ σ_θ_sq σ_τ_sq : ℝ) :
    reflectorCovMatrix r dr_dθ dr_dτ θ σ_θ_sq σ_τ_sq 1 0 =
      reflectorCovXY r dr_dθ dr_dτ θ σ_θ_sq σ_τ_sq := by unfold reflectorCovMatrix; rfl

@[simp] theorem reflectorCovMatrix_apply_11 (r dr_dθ dr_dτ θ σ_θ_sq σ_τ_sq : ℝ) :
    reflectorCovMatrix r dr_dθ dr_dτ θ σ_θ_sq σ_τ_sq 1 1 =
      reflectorVarY r dr_dθ dr_dτ θ σ_θ_sq σ_τ_sq := by unfold reflectorCovMatrix; rfl

/-- The reflector covariance matrix $\mathbf{V}_s$ is symmetric. -/
theorem reflectorCovMatrix_isSymm (r dr_dθ dr_dτ θ σ_θ_sq σ_τ_sq : ℝ) :
    (reflectorCovMatrix r dr_dθ dr_dτ θ σ_θ_sq σ_τ_sq).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Canonical matrix quadratic form identity $\mathbf{u} \cdot (\mathbf{V}_s \mathbf{u}) =
\left((\frac{\partial r}{\partial \theta}\cos\theta - r\sin\theta)u_0 +
(\frac{\partial r}{\partial \theta}\sin\theta + r\cos\theta)u_1\right)^2 \sigma_\theta^2 +
\left(\frac{\partial r}{\partial \tau}(\cos\theta\,u_0 + \sin\theta\,u_1)\right)^2
\sigma_\tau^2$. -/
theorem reflectorCovMatrix_dotProduct_mulVec_eq (r dr_dθ dr_dτ θ σ_θ_sq σ_τ_sq : ℝ)
    (u : Fin 2 → ℝ) :
    dotProduct u (reflectorCovMatrix r dr_dθ dr_dτ θ σ_θ_sq σ_τ_sq *ᵥ u) =
      ((dr_dθ * Real.cos θ - r * Real.sin θ) * u 0 +
          (dr_dθ * Real.sin θ + r * Real.cos θ) * u 1) ^ 2 * σ_θ_sq +
        (dr_dτ * Real.cos θ * u 0 + dr_dτ * Real.sin θ * u 1) ^ 2 * σ_τ_sq := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, reflectorCovMatrix_apply_00,
    reflectorCovMatrix_apply_01, reflectorCovMatrix_apply_10, reflectorCovMatrix_apply_11,
    reflectorVarX_def, reflectorVarY_def, reflectorCovXY_def]
  ring

/-- The quadratic form $\mathbf{u}^T \mathbf{V}_s \mathbf{u}$ associated with the reflector
covariance matrix $\mathbf{V}_s$ is a sum of squares weighted by $\sigma_\theta^2$ and
$\sigma_\tau^2$, and is therefore non-negative whenever $\sigma_\theta^2 \ge 0$ and
$\sigma_\tau^2 \ge 0$. -/
theorem reflectorCovMatrix_quadForm_nonneg (r dr_dθ dr_dτ θ : ℝ) {σ_θ_sq σ_τ_sq : ℝ}
    (hθ : 0 ≤ σ_θ_sq) (hτ : 0 ≤ σ_τ_sq) (u : Fin 2 → ℝ) :
    0 ≤ dotProduct u (reflectorCovMatrix r dr_dθ dr_dτ θ σ_θ_sq σ_τ_sq *ᵥ u) := by
  rw [reflectorCovMatrix_dotProduct_mulVec_eq]; positivity

/-- The determinant of the reflector covariance matrix $\mathbf{V}_s$ equals
$r^2 \left(\frac{\partial r}{\partial \tau}\right)^2 \sigma_\theta^2 \sigma_\tau^2$. -/
theorem det_reflectorCovMatrix (r dr_dθ dr_dτ θ σ_θ_sq σ_τ_sq : ℝ) :
    (reflectorCovMatrix r dr_dθ dr_dτ θ σ_θ_sq σ_τ_sq).det =
      r ^ 2 * dr_dτ ^ 2 * σ_θ_sq * σ_τ_sq := by
  rw [Matrix.det_fin_two]
  simp only [reflectorCovMatrix_apply_00, reflectorCovMatrix_apply_01, reflectorCovMatrix_apply_10,
    reflectorCovMatrix_apply_11, reflectorVarX_def, reflectorVarY_def, reflectorCovXY_def]
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  calc
    ((dr_dθ * Real.cos θ - r * Real.sin θ) ^ 2 * σ_θ_sq + (dr_dτ * Real.cos θ) ^ 2 * σ_τ_sq) *
        ((dr_dθ * Real.sin θ + r * Real.cos θ) ^ 2 * σ_θ_sq + (dr_dτ * Real.sin θ) ^ 2 * σ_τ_sq) -
      ((dr_dθ * Real.cos θ - r * Real.sin θ) * (dr_dθ * Real.sin θ + r * Real.cos θ) * σ_θ_sq +
        dr_dτ * Real.cos θ * (dr_dτ * Real.sin θ) * σ_τ_sq) *
      ((dr_dθ * Real.cos θ - r * Real.sin θ) * (dr_dθ * Real.sin θ + r * Real.cos θ) * σ_θ_sq +
        dr_dτ * Real.cos θ * (dr_dτ * Real.sin θ) * σ_τ_sq) =
      r ^ 2 * dr_dτ ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 2 * σ_θ_sq * σ_τ_sq := by ring
    _ = r ^ 2 * dr_dτ ^ 2 * σ_θ_sq * σ_τ_sq := by rw [hcs]; ring

/-- Whenever $r \ne 0$, $\frac{\partial r}{\partial \tau} \ne 0$, $\sigma_\theta^2 > 0$, and
$\sigma_\tau^2 > 0$, the quadratic form $\mathbf{u} \cdot (\mathbf{V}_s \mathbf{u})$ is
strictly positive for every non-zero $\mathbf{u} \ne 0$ (strict positive definiteness). -/
theorem reflectorCovMatrix_quadForm_pos {r dr_dθ dr_dτ θ σ_θ_sq σ_τ_sq : ℝ}
    (hr : r ≠ 0) (hdr : dr_dτ ≠ 0) (hθ : 0 < σ_θ_sq) (hτ : 0 < σ_τ_sq)
    {u : Fin 2 → ℝ} (hu : u ≠ 0) :
    0 < dotProduct u (reflectorCovMatrix r dr_dθ dr_dτ θ σ_θ_sq σ_τ_sq *ᵥ u) := by
  rw [reflectorCovMatrix_dotProduct_mulVec_eq]
  by_contra hle
  push Not at hle
  have h1 :
      0 ≤ ((dr_dθ * Real.cos θ - r * Real.sin θ) * u 0 +
          (dr_dθ * Real.sin θ + r * Real.cos θ) * u 1) ^ 2 * σ_θ_sq := by positivity
  have h2 : 0 ≤ (dr_dτ * Real.cos θ * u 0 + dr_dτ * Real.sin θ * u 1) ^ 2 * σ_τ_sq := by
    positivity
  have hsq1_zero :
      ((dr_dθ * Real.cos θ - r * Real.sin θ) * u 0 +
          (dr_dθ * Real.sin θ + r * Real.cos θ) * u 1) ^ 2 * σ_θ_sq = 0 :=
    le_antisymm (by linarith) h1
  have hzero1 :
      (dr_dθ * Real.cos θ - r * Real.sin θ) * u 0 +
          (dr_dθ * Real.sin θ + r * Real.cos θ) * u 1 = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq1_zero).resolve_right (ne_of_gt hθ))
  have hsq2_zero : (dr_dτ * Real.cos θ * u 0 + dr_dτ * Real.sin θ * u 1) ^ 2 * σ_τ_sq = 0 :=
    le_antisymm (by linarith) h2
  have hzero2 : dr_dτ * Real.cos θ * u 0 + dr_dτ * Real.sin θ * u 1 = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq2_zero).resolve_right (ne_of_gt hτ))
  have hcossin : Real.cos θ * u 0 + Real.sin θ * u 1 = 0 := by
    have hfac : dr_dτ * (Real.cos θ * u 0 + Real.sin θ * u 1) = 0 := by linarith
    exact (mul_eq_zero.mp hfac).resolve_left hdr
  have hortho : r * (-(Real.sin θ * u 0) + Real.cos θ * u 1) = 0 := by
    calc
      r * (-(Real.sin θ * u 0) + Real.cos θ * u 1) =
          ((dr_dθ * Real.cos θ - r * Real.sin θ) * u 0 +
            (dr_dθ * Real.sin θ + r * Real.cos θ) * u 1) -
            dr_dθ * (Real.cos θ * u 0 + Real.sin θ * u 1) := by ring
      _ = 0 := by rw [hzero1, hcossin]; ring
  have hperp : -Real.sin θ * u 0 + Real.cos θ * u 1 = 0 := by
    have h := (mul_eq_zero.mp hortho).resolve_left hr
    linarith
  have hsq : u 0 ^ 2 + u 1 ^ 2 = 0 := by
    have hcs := Real.cos_sq_add_sin_sq θ
    calc
      u 0 ^ 2 + u 1 ^ 2 =
          (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (u 0 ^ 2 + u 1 ^ 2) := by rw [hcs, one_mul]
      _ = (Real.cos θ * u 0 + Real.sin θ * u 1) ^ 2 +
            (-Real.sin θ * u 0 + Real.cos θ * u 1) ^ 2 := by ring
      _ = 0 := by rw [hcossin, hperp]; ring
  have hu0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  have hu1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  apply hu
  ext i
  fin_cases i <;> simp [hu0, hu1]

/-- The $2 \times 2$ reflector covariance matrix $\mathbf{V}_i$ constructed directly from a path
measurement $M_i = (\theta_i, \tau_i) \in \mathcal{M}_e$ and its variance pair
$V_i = (\sigma_{\theta_i}^2, \sigma_{\tau_i}^2) \in \mathrm{var}(\mathcal{M}_e)$ with user
distance $d_{ub}$, user angle $\phi$, and speed of light $c_0$. -/
noncomputable def reflectorCovMatrixOf (c0 d_ub φ : ℝ) (M : PathMeasurement)
    (V : MeasurementVariance) : Matrix (Fin 2) (Fin 2) ℝ :=
  reflectorCovMatrix
    (reflectorRadius c0 M.toa d_ub φ M.aoa)
    (reflectorRadiusDerivTheta c0 M.toa d_ub φ M.aoa)
    (reflectorRadiusDerivTau c0 M.toa d_ub φ M.aoa)
    M.aoa V.varAoa V.varToa

theorem reflectorCovMatrixOf_def (c0 d_ub φ : ℝ) (M : PathMeasurement)
    (V : MeasurementVariance) :
    reflectorCovMatrixOf c0 d_ub φ M V =
      reflectorCovMatrix
        (reflectorRadius c0 M.toa d_ub φ M.aoa)
        (reflectorRadiusDerivTheta c0 M.toa d_ub φ M.aoa)
        (reflectorRadiusDerivTau c0 M.toa d_ub φ M.aoa)
        M.aoa V.varAoa V.varToa := by
  unfold reflectorCovMatrixOf; rfl

/-- Strict positivity of $\det(\mathbf{V}_i)$ and invertibility of `reflectorCovMatrixOf` whenever
$c_0 > 0$, $0 \le d_{ub} < c_0 \tau_i$, $\sigma_{\theta_i}^2 > 0$, and $\sigma_{\tau_i}^2 > 0$. -/
theorem reflectorCovMatrixOf_det_pos {c0 d_ub : ℝ} (hc0 : 0 < c0) (hd : 0 ≤ d_ub) (φ : ℝ)
    {M : PathMeasurement} (hτ : d_ub < c0 * M.toa)
    {V : MeasurementVariance} (hθ : 0 < V.varAoa) (hτ_var : 0 < V.varToa) :
    0 < (reflectorCovMatrixOf c0 d_ub φ M V).det := by
  rw [reflectorCovMatrixOf_def, det_reflectorCovMatrix]
  have hr := reflectorRadius_pos hd hτ φ M.aoa
  have hdr := reflectorRadiusDerivTau_pos hc0 hd hτ φ M.aoa
  positivity

/-- Under non-degenerate measurement conditions ($c_0 > 0$, $0 \le d_{ub} < c_0 \tau_i$,
$\sigma_{\theta_i}^2 > 0$, $\sigma_{\tau_i}^2 > 0$), `reflectorCovMatrixOf` is invertible with
`V * V⁻¹ = 1` and `V⁻¹ * V = 1`. -/
theorem reflectorCovMatrixOf_mul_inv {c0 d_ub : ℝ} (hc0 : 0 < c0) (hd : 0 ≤ d_ub) (φ : ℝ)
    {M : PathMeasurement} (hτ : d_ub < c0 * M.toa)
    {V : MeasurementVariance} (hθ : 0 < V.varAoa) (hτ_var : 0 < V.varToa) :
    reflectorCovMatrixOf c0 d_ub φ M V * (reflectorCovMatrixOf c0 d_ub φ M V)⁻¹ = 1 ∧
      (reflectorCovMatrixOf c0 d_ub φ M V)⁻¹ * reflectorCovMatrixOf c0 d_ub φ M V = 1 := by
  have hunit : IsUnit (reflectorCovMatrixOf c0 d_ub φ M V).det :=
    (reflectorCovMatrixOf_det_pos hc0 hd φ hτ hθ hτ_var).ne'.isUnit
  exact ⟨Matrix.mul_nonsing_inv _ hunit, Matrix.nonsing_inv_mul _ hunit⟩

/-- Joint non-vacuity witness for the Section II and Appendix A system model: concrete valid
parameters satisfy all ellipse, AoA ray/line, uniqueness, positivity, and covariance invertibility
hypotheses simultaneously. -/
theorem systemModel_nonvacuous :
    let c0 : ℝ := 1
    let φ : ℝ := 0
    let d_ub : ℝ := 1
    let M : PathMeasurement := ⟨Real.pi / 4, 2⟩
    let V : MeasurementVariance := ⟨1, 1⟩
    let p_u : Point2D := point2D (d_ub * Real.cos φ) (d_ub * Real.sin φ)
    0 < c0 ∧ 0 ≤ d_ub ∧ ‖p_u‖ < c0 * M.toa ∧ Real.cos M.aoa ≠ 0 ∧
      0 < V.varAoa ∧ 0 < V.varToa ∧
      reflectorMap c0 M.toa M.aoa p_u ∈ toaEllipseLocus p_u 0 c0 M.toa ∧
      reflectorMap c0 M.toa M.aoa p_u ∈ aoaLineLocus 0 M.aoa ∧
      0 < (reflectorCovMatrixOf c0 d_ub φ M V).det := by
  dsimp only
  have hcos : Real.cos (Real.pi / 4) ≠ 0 := by rw [Real.cos_pi_div_four]; positivity
  have hnorm : ‖point2D (1 * Real.cos 0) (1 * Real.sin 0)‖ = 1 :=
    norm_point2D_mul_cos_sin zero_le_one 0
  have hτ : ‖point2D (1 * Real.cos 0) (1 * Real.sin 0)‖ < 1 * 2 := by linarith
  exact ⟨one_pos, zero_le_one, hτ, hcos, one_pos, one_pos,
    reflectorMap_mem_toaEllipseLocus (Real.pi / 4) hτ,
    reflectorMap_mem_aoaLineLocus hcos hτ,
    reflectorCovMatrixOf_det_pos one_pos zero_le_one 0 (by norm_num : (1 : ℝ) < 1 * 2)
      one_pos one_pos⟩

end Papers.arxiv_2406_00563
