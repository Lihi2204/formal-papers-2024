module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiki Jikumaru, "Symmetries in the linear
   theory of the deformation of thin shells", arXiv:2406.05997 (v2),
   https://arxiv.org/abs/2406.05997. Original paper copyright (c) 2024 Yoshiki Jikumaru, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05997.Preliminaries
public import Papers.arxiv_2406_05997.SymmetryTheory

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Explicit Three-Dimensional Curvature-Line Surfaces and Solitonic Realizations

This module constructs four explicit smooth three-dimensional surfaces in $\mathbb{R}^3$ in
curvature-line coordinates, proves `IsCurvatureLineOn`, and evaluates all intrinsic and extrinsic
invariants (`metricA1`, `metricA2`, `unitTan1`, `unitTan2`, `ParametricSurface.unitNormal`,
`coeffP`, `coeffQ`, `coeffH0`, `coeffK0`, `principalCurv1`, `principalCurv2`, `curvRadius1`,
`curvRadius2`, `ParametricSurface.meanCurvature`, and `ParametricSurface.gaussCurvature`) under
standard Lean axioms:

1. **Revolution torus (`torusPatch`, `torusPoint`)**: global non-umbilical curvature-line torus
   with major radius $2$ and minor radius $1$, evaluated at `(0, π / 3)` where $p \neq 0$,
   $H_\circ \neq 0$, $K_\circ \neq 0$, $R_1 \neq R_2$, and $\mathcal{H} \neq 0$.
2. **Catenoid (`catenoidPatch`)**: global conformal curvature-line minimal surface realizing
   `catenoidConformalFactor` ($A_1 = A_2 = e^u$, $H_\circ = e^{-u}$, $K_\circ = -e^{-u}$,
   $\mathcal{H} = 0$).
3. **CMC circular cylinder (`cmcCylinderPatch`)**: for every $\mathcal{H} \neq 0$, a global
   conformal curvature-line cylinder realizing the elliptic sinh-Gordon solution $u = 0$
   ($A_1 = A_2 = 1$, $H_\circ = 0$, $K_\circ = -2\mathcal{H}$, constant mean curvature
   $\mathcal{H}$).
4. **Beltrami pseudosphere (`pseudospherePatch`)**: for every $\rho > 0$, a curvature-line surface
   on `pseudosphereDomain` realizing `pseudosphereAngle ρ` ($A_1 = \cos u$, $A_2 = \sin u$,
   $H_\circ = -\rho^{-1}\sin u$, $K_\circ = \rho^{-1}\cos u$, $\mathcal{K} = -1/\rho^2$).

## Source correspondence

Realizes the solitonic curvature-line surface classes of Section 7 (`main_2nd.tex`, lines 645–726)
of `arXiv:2406.05997v2` (Examples 7.2–7.4, eqs. (56), (61), (66)) together with the general
non-umbilical witness `torusPatch`.

## Formalization Notes

None.
-/

public section

open Set WithLp
open scoped ContDiff EuclideanSpace RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2406_05997

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Private coordinate calculus and surface-of-revolution toolkit -/

section PrivateToolkit

private lemma contDiff_coord0 : ContDiff ℝ ⊤ (fun x : ℝ² ↦ x 0) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff

private lemma contDiff_coord1 : ContDiff ℝ ⊤ (fun x : ℝ² ↦ x 1) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff

private lemma contDiff_toLp_three {n : WithTop ℕ∞} {f₀ f₁ f₂ : ℝ² → ℝ}
    (h0 : ContDiff ℝ n f₀) (h1 : ContDiff ℝ n f₁) (h2 : ContDiff ℝ n f₂) :
    ContDiff ℝ n (fun x : ℝ² ↦ (toLp 2 ![f₀ x, f₁ x, f₂ x] : ℝ³)) := by
  have hfun : (fun x : ℝ² ↦ (toLp 2 ![f₀ x, f₁ x, f₂ x] : ℝ³)) =
      fun x ↦ f₀ x • EuclideanSpace.single 0 (1 : ℝ) +
        f₁ x • EuclideanSpace.single 1 (1 : ℝ) + f₂ x • EuclideanSpace.single 2 (1 : ℝ) := by
    funext x; ext k; fin_cases k <;> simp
  rw [hfun]
  exact ((h0.smul contDiff_const).add (h1.smul contDiff_const)).add (h2.smul contDiff_const)

private lemma norm_toLp_three (a b c : ℝ) :
    ‖(toLp 2 ![a, b, c] : ℝ³)‖ = √(a ^ 2 + b ^ 2 + c ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]

private lemma inner_toLp_three (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    ⟪(toLp 2 ![a₀, a₁, a₂] : ℝ³), (toLp 2 ![b₀, b₁, b₂] : ℝ³)⟫ =
      a₀ * b₀ + a₁ * b₁ + a₂ * b₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
  simp [mul_comm]

private lemma cross3_toLp_three (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    InnerProductGeometry.cross3 (toLp 2 ![a₀, a₁, a₂]) (toLp 2 ![b₀, b₁, b₂]) =
      toLp 2 ![a₁ * b₂ - a₂ * b₁, a₂ * b₀ - a₀ * b₂, a₀ * b₁ - a₁ * b₀] := by
  ext k; fin_cases k <;> simp [InnerProductGeometry.cross3_apply_zero,
    InnerProductGeometry.cross3_apply_one, InnerProductGeometry.cross3_apply_two]

private lemma smul_toLp_three (c a₀ a₁ a₂ : ℝ) :
    c • (toLp 2 ![a₀, a₁, a₂] : ℝ³) = toLp 2 ![c * a₀, c * a₁, c * a₂] := by
  ext k; fin_cases k <;> simp

private lemma paramTangent_zero_of_coords {r : ℝ² → ℝ³} {x : ℝ²} {a₀ a₁ a₂ : ℝ}
    (hr : DifferentiableAt ℝ r x)
    (h0 : HasDerivAt (fun t : ℝ ↦ (r (toLp 2 ![t, x 1])).ofLp 0) a₀ (x 0))
    (h1 : HasDerivAt (fun t : ℝ ↦ (r (toLp 2 ![t, x 1])).ofLp 1) a₁ (x 0))
    (h2 : HasDerivAt (fun t : ℝ ↦ (r (toLp 2 ![t, x 1])).ofLp 2) a₂ (x 0)) :
    ParametricSurface.paramTangent r x 0 = toLp 2 ![a₀, a₁, a₂] := by
  have hc (k : Fin 3) : DifferentiableAt ℝ (fun y : ℝ² ↦ (r y).ofLp k) x :=
    (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) k : ℝ³ →L[ℝ] ℝ).differentiableAt.comp x hr
  ext k
  change (ParametricSurface.paramTangent r x 0).ofLp k = (toLp 2 ![a₀, a₁, a₂] : ℝ³).ofLp k
  rw [ofLp_paramTangent_zero hr k]
  fin_cases k
  · exact MinimalSurface.partialX_eq_of_hasDerivAt (hc 0) h0
  · exact MinimalSurface.partialX_eq_of_hasDerivAt (hc 1) h1
  · exact MinimalSurface.partialX_eq_of_hasDerivAt (hc 2) h2

private lemma paramTangent_one_of_coords {r : ℝ² → ℝ³} {x : ℝ²} {a₀ a₁ a₂ : ℝ}
    (hr : DifferentiableAt ℝ r x)
    (h0 : HasDerivAt (fun t : ℝ ↦ (r (toLp 2 ![x 0, t])).ofLp 0) a₀ (x 1))
    (h1 : HasDerivAt (fun t : ℝ ↦ (r (toLp 2 ![x 0, t])).ofLp 1) a₁ (x 1))
    (h2 : HasDerivAt (fun t : ℝ ↦ (r (toLp 2 ![x 0, t])).ofLp 2) a₂ (x 1)) :
    ParametricSurface.paramTangent r x 1 = toLp 2 ![a₀, a₁, a₂] := by
  have hc (k : Fin 3) : DifferentiableAt ℝ (fun y : ℝ² ↦ (r y).ofLp k) x :=
    (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) k : ℝ³ →L[ℝ] ℝ).differentiableAt.comp x hr
  ext k
  change (ParametricSurface.paramTangent r x 1).ofLp k = (toLp 2 ![a₀, a₁, a₂] : ℝ³).ofLp k
  rw [ofLp_paramTangent_one hr k]
  fin_cases k
  · exact MinimalSurface.partialY_eq_of_hasDerivAt (hc 0) h0
  · exact MinimalSurface.partialY_eq_of_hasDerivAt (hc 1) h1
  · exact MinimalSurface.partialY_eq_of_hasDerivAt (hc 2) h2

private lemma partialX_of_coord0 {f : ℝ → ℝ} {f' : ℝ} {x : ℝ²} (hf : HasDerivAt f f' (x 0)) :
    MinimalSurface.partialX (fun y : ℝ² ↦ f (y 0)) x = f' :=
  MinimalSurface.partialX_eq_of_hasDerivAt
    (hf.differentiableAt.comp x (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt)
    (by simpa using hf)

private lemma partialY_of_coord0 (f : ℝ → ℝ) (x : ℝ²) :
    MinimalSurface.partialY (fun y : ℝ² ↦ f (y 0)) x = 0 := by
  by_cases hdiff : DifferentiableAt ℝ (fun y : ℝ² ↦ f (y 0)) x
  · exact MinimalSurface.partialY_eq_of_hasDerivAt hdiff
      (by simpa using hasDerivAt_const (x 1) (f (x 0)))
  · rw [MinimalSurface.partialY_def, fderiv_zero_of_not_differentiableAt hdiff]; rfl

private lemma partialY_of_coord1 {f : ℝ → ℝ} {f' : ℝ} {x : ℝ²} (hf : HasDerivAt f f' (x 1)) :
    MinimalSurface.partialY (fun y : ℝ² ↦ f (y 1)) x = f' :=
  MinimalSurface.partialY_eq_of_hasDerivAt
    (hf.differentiableAt.comp x (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt)
    (by simpa using hf)

private lemma hasDerivAt_cos_mul_const (freq t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (freq * s)) (-freq * Real.sin (freq * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ freq * s) freq t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul freq
  exact ((Real.hasDerivAt_cos (freq * t)).comp t hlin).congr_deriv (by ring)

private lemma hasDerivAt_sin_mul_const (freq t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (freq * s)) (freq * Real.cos (freq * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ freq * s) freq t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul freq
  exact ((Real.hasDerivAt_sin (freq * t)).comp t hlin).congr_deriv (by ring)

private lemma hasDerivAt_inv_cosh (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (Real.cosh s)⁻¹) (-(Real.sinh t / Real.cosh t ^ 2)) t :=
  ((Real.hasDerivAt_cosh t).inv (Real.cosh_pos t).ne').congr_deriv (by ring)

private lemma hasDerivAt_tanh (t : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh t ^ 2) t := by
  have h : Real.tanh = fun s ↦ Real.sinh s / Real.cosh s := funext Real.tanh_eq_sinh_div_cosh
  rw [h]
  refine ((Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t)
    (Real.cosh_pos t).ne').congr_deriv ?_
  have hc := Real.cosh_sq_sub_sinh_sq t
  field_simp [(Real.cosh_pos t).ne']; linarith

private lemma tanh_sq_add_inv_cosh_sq (t : ℝ) : Real.tanh t ^ 2 + (Real.cosh t)⁻¹ ^ 2 = 1 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have hc := Real.cosh_sq_sub_sinh_sq t
  field_simp [(Real.cosh_pos t).ne']; linarith

private lemma continuous_sliceX (x₁ : ℝ) :
    Continuous (fun t : ℝ ↦ (toLp 2 ![t, x₁] : ℝ²)) := by
  have hfun : (fun t : ℝ ↦ (toLp 2 ![t, x₁] : ℝ²)) =
      fun t ↦ t • EuclideanSpace.single 0 (1 : ℝ) + x₁ • EuclideanSpace.single 1 (1 : ℝ) := by
    funext t; ext i; fin_cases i <;> simp
  rw [hfun]; exact (continuous_id.smul continuous_const).add continuous_const

private lemma continuous_sliceY (x₀ : ℝ) :
    Continuous (fun t : ℝ ↦ (toLp 2 ![x₀, t] : ℝ²)) := by
  have hfun : (fun t : ℝ ↦ (toLp 2 ![x₀, t] : ℝ²)) =
      fun t ↦ x₀ • EuclideanSpace.single 0 (1 : ℝ) + t • EuclideanSpace.single 1 (1 : ℝ) := by
    funext t; ext i; fin_cases i <;> simp
  rw [hfun]; exact continuous_const.add (continuous_id.smul continuous_const)

private structure RevData where
  R : ℝ → ℝ
  Z : ℝ → ℝ
  R' : ℝ → ℝ
  Z' : ℝ → ℝ
  a₁ : ℝ → ℝ
  freq : ℝ
  σ : ℝ
  U : Set ℝ²
  hU : IsOpen U
  hR : ContDiff ℝ ⊤ R
  hZ : ContDiff ℝ ⊤ Z
  hR' : ∀ t, HasDerivAt R (R' t) t
  hZ' : ∀ t, HasDerivAt Z (Z' t) t
  hσ : σ ^ 2 = 1
  ha₁ : ∀ x ∈ U, 0 < a₁ (x 0)
  ha₂ : ∀ x ∈ U, 0 < R (x 0) * freq
  hsq : ∀ x ∈ U, R' (x 0) ^ 2 + Z' (x 0) ^ 2 = a₁ (x 0) ^ 2

private def RevData.surf (d : RevData) (x : ℝ²) : ℝ³ :=
  toLp 2 ![d.R (x 0) * Real.cos (d.freq * x 1),
    d.σ * d.R (x 0) * Real.sin (d.freq * x 1), d.Z (x 0)]

private lemma RevData.contDiff (d : RevData) : ContDiff ℝ ⊤ d.surf :=
  contDiff_toLp_three
    ((d.hR.comp contDiff_coord0).mul
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_coord1)))
    ((contDiff_const.mul (d.hR.comp contDiff_coord0)).mul
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_coord1)))
    (d.hZ.comp contDiff_coord0)

private lemma RevData.paramTangent_zero (d : RevData) (x : ℝ²) :
    ParametricSurface.paramTangent d.surf x 0 =
      toLp 2 ![d.R' (x 0) * Real.cos (d.freq * x 1),
        d.σ * d.R' (x 0) * Real.sin (d.freq * x 1), d.Z' (x 0)] := by
  refine paramTangent_zero_of_coords (d.contDiff.differentiable (by simp) x) ?_ ?_ ?_
  · simpa [RevData.surf] using (d.hR' (x 0)).mul_const (Real.cos (d.freq * x 1))
  · simpa [RevData.surf, mul_assoc] using
      (((d.hR' (x 0)).const_mul d.σ).mul_const (Real.sin (d.freq * x 1))).congr_deriv (by ring)
  · simpa [RevData.surf] using d.hZ' (x 0)

private lemma RevData.paramTangent_one (d : RevData) (x : ℝ²) :
    ParametricSurface.paramTangent d.surf x 1 =
      toLp 2 ![-(d.R (x 0) * d.freq) * Real.sin (d.freq * x 1),
        d.σ * (d.R (x 0) * d.freq) * Real.cos (d.freq * x 1), 0] := by
  refine paramTangent_one_of_coords (d.contDiff.differentiable (by simp) x) ?_ ?_ ?_
  · simpa [RevData.surf] using
      ((hasDerivAt_cos_mul_const d.freq (x 1)).const_mul (d.R (x 0))).congr_deriv (by ring)
  · simpa [RevData.surf] using
      ((hasDerivAt_sin_mul_const d.freq (x 1)).const_mul (d.σ * d.R (x 0))).congr_deriv (by ring)
  · simpa [RevData.surf] using hasDerivAt_const (x 1) (d.Z (x 0))

private lemma RevData.metricA1_eq (d : RevData) {x : ℝ²} (hx : x ∈ d.U) :
    metricA1 d.surf x = d.a₁ (x 0) := by
  rw [metricA1_def, d.paramTangent_zero, norm_toLp_three]
  have hrad : (d.R' (x 0) * Real.cos (d.freq * x 1)) ^ 2 +
      (d.σ * d.R' (x 0) * Real.sin (d.freq * x 1)) ^ 2 + d.Z' (x 0) ^ 2 = d.a₁ (x 0) ^ 2 := by
    linear_combination d.R' (x 0) ^ 2 * Real.sin (d.freq * x 1) ^ 2 * d.hσ +
      d.R' (x 0) ^ 2 * Real.cos_sq_add_sin_sq (d.freq * x 1) + d.hsq x hx
  rw [hrad, Real.sqrt_sq (d.ha₁ x hx).le]

private lemma RevData.metricA2_at (d : RevData) {x : ℝ²} (ha₂ : 0 < d.R (x 0) * d.freq) :
    metricA2 d.surf x = d.R (x 0) * d.freq := by
  rw [metricA2_def, d.paramTangent_one, norm_toLp_three]
  have hrad : (-(d.R (x 0) * d.freq) * Real.sin (d.freq * x 1)) ^ 2 +
      (d.σ * (d.R (x 0) * d.freq) * Real.cos (d.freq * x 1)) ^ 2 + 0 ^ 2 =
        (d.R (x 0) * d.freq) ^ 2 := by
    linear_combination (d.R (x 0) * d.freq) ^ 2 * Real.cos (d.freq * x 1) ^ 2 * d.hσ +
      (d.R (x 0) * d.freq) ^ 2 * Real.sin_sq_add_cos_sq (d.freq * x 1)
  rw [hrad, Real.sqrt_sq ha₂.le]

private lemma RevData.metricA2_eq (d : RevData) {x : ℝ²} (hx : x ∈ d.U) :
    metricA2 d.surf x = d.R (x 0) * d.freq :=
  d.metricA2_at (d.ha₂ x hx)

private lemma RevData.firstFundForm_zero_one (d : RevData) (x : ℝ²) :
    ParametricSurface.firstFundForm d.surf x 0 1 = 0 := by
  rw [ParametricSurface.firstFundForm_apply, d.paramTangent_zero, d.paramTangent_one,
    inner_toLp_three]
  linear_combination d.R' (x 0) * (d.R (x 0) * d.freq) *
    Real.sin (d.freq * x 1) * Real.cos (d.freq * x 1) * d.hσ

private lemma RevData.normalCross_eq (d : RevData) (x : ℝ²) :
    ParametricSurface.normalCross d.surf x =
      toLp 2 ![-d.σ * d.Z' (x 0) * (d.R (x 0) * d.freq) * Real.cos (d.freq * x 1),
        -d.Z' (x 0) * (d.R (x 0) * d.freq) * Real.sin (d.freq * x 1),
        d.σ * d.R' (x 0) * (d.R (x 0) * d.freq)] := by
  rw [ParametricSurface.normalCross_def, ← InnerProductGeometry.cross3_def,
    d.paramTangent_zero, d.paramTangent_one, cross3_toLp_three]
  ext k; fin_cases k
  · simp; ring
  · simp; ring
  · change d.R' (x 0) * Real.cos (d.freq * x 1) *
        (d.σ * (d.R (x 0) * d.freq) * Real.cos (d.freq * x 1)) -
      d.σ * d.R' (x 0) * Real.sin (d.freq * x 1) *
        (-(d.R (x 0) * d.freq) * Real.sin (d.freq * x 1)) =
      d.σ * d.R' (x 0) * (d.R (x 0) * d.freq)
    linear_combination d.σ * d.R' (x 0) * (d.R (x 0) * d.freq) *
      Real.cos_sq_add_sin_sq (d.freq * x 1)

private lemma RevData.norm_normalCross (d : RevData) {x : ℝ²} (hx : x ∈ d.U) :
    ‖ParametricSurface.normalCross d.surf x‖ = d.a₁ (x 0) * (d.R (x 0) * d.freq) := by
  rw [d.normalCross_eq, norm_toLp_three]
  have hrad : (-d.σ * d.Z' (x 0) * (d.R (x 0) * d.freq) * Real.cos (d.freq * x 1)) ^ 2 +
      (-d.Z' (x 0) * (d.R (x 0) * d.freq) * Real.sin (d.freq * x 1)) ^ 2 +
      (d.σ * d.R' (x 0) * (d.R (x 0) * d.freq)) ^ 2 = (d.a₁ (x 0) * (d.R (x 0) * d.freq)) ^ 2 := by
    linear_combination (d.R (x 0) * d.freq) ^ 2 *
      (d.Z' (x 0) ^ 2 * Real.cos (d.freq * x 1) ^ 2 + d.R' (x 0) ^ 2) * d.hσ +
      (d.R (x 0) * d.freq) ^ 2 * d.Z' (x 0) ^ 2 * Real.cos_sq_add_sin_sq (d.freq * x 1) +
      (d.R (x 0) * d.freq) ^ 2 * d.hsq x hx
  rw [hrad, Real.sqrt_sq (mul_pos (d.ha₁ x hx) (d.ha₂ x hx)).le]

private lemma RevData.unitTan1_eq (d : RevData) {x : ℝ²} (hx : x ∈ d.U) :
    unitTan1 d.surf x =
      toLp 2 ![(d.R' (x 0) / d.a₁ (x 0)) * Real.cos (d.freq * x 1),
        d.σ * (d.R' (x 0) / d.a₁ (x 0)) * Real.sin (d.freq * x 1), d.Z' (x 0) / d.a₁ (x 0)] := by
  rw [unitTan1_def, d.metricA1_eq hx, d.paramTangent_zero, smul_toLp_three]
  ext k; fin_cases k <;> simp <;> ring

private lemma RevData.unitTan2_at (d : RevData) {x : ℝ²} (ha₂ : 0 < d.R (x 0) * d.freq) :
    unitTan2 d.surf x =
      toLp 2 ![-Real.sin (d.freq * x 1), d.σ * Real.cos (d.freq * x 1), 0] := by
  rw [unitTan2_def, d.metricA2_at ha₂, d.paramTangent_one, smul_toLp_three]
  obtain ⟨hR0, hfr⟩ := mul_ne_zero_iff.mp ha₂.ne'
  ext k; fin_cases k <;> simp <;> field_simp [hR0, hfr]

private lemma RevData.unitNormal_eq (d : RevData) {x : ℝ²} (hx : x ∈ d.U) :
    ParametricSurface.unitNormal d.surf x =
      toLp 2 ![-d.σ * (d.Z' (x 0) / d.a₁ (x 0)) * Real.cos (d.freq * x 1),
        -(d.Z' (x 0) / d.a₁ (x 0)) * Real.sin (d.freq * x 1),
        d.σ * (d.R' (x 0) / d.a₁ (x 0))] := by
  rw [ParametricSurface.unitNormal_def, d.norm_normalCross hx, d.normalCross_eq, smul_toLp_three]
  have h1 : d.a₁ (x 0) ≠ 0 := (d.ha₁ x hx).ne'
  obtain ⟨hR0, hfr⟩ := mul_ne_zero_iff.mp (d.ha₂ x hx).ne'
  ext k; fin_cases k <;> simp <;> field_simp [h1, hR0, hfr]

private lemma RevData.isCurvatureLineOn (d : RevData) : IsCurvatureLineOn d.surf d.U := by
  rw [isCurvatureLineOn_iff]
  refine ⟨d.hU, (d.contDiff.of_le le_top).contDiffOn,
    fun x hx ↦ ?_, fun x _ ↦ d.firstFundForm_zero_one x, fun x hx ↦ ?_⟩
  · intro h0; have hn := d.norm_normalCross hx; rw [h0, norm_zero] at hn
    exact (mul_pos (d.ha₁ x hx) (d.ha₂ x hx)).ne hn
  · rw [ParametricSurface.secondFundFormMat_apply, ParametricSurface.paramSecondDeriv_def,
      ← ParametricSurface.paramTangent_def, d.unitNormal_eq hx]
    have hfun : (fun y ↦ ParametricSurface.paramTangent d.surf y 1) =
        fun y ↦ toLp 2 ![-(d.R (y 0) * d.freq) * Real.sin (d.freq * y 1),
          d.σ * (d.R (y 0) * d.freq) * Real.cos (d.freq * y 1), 0] := funext d.paramTangent_one
    have hcd : ContDiff ℝ ⊤ (fun y : ℝ² ↦ (toLp 2 ![-(d.R (y 0) * d.freq) * Real.sin (d.freq * y 1),
        d.σ * (d.R (y 0) * d.freq) * Real.cos (d.freq * y 1), 0] : ℝ³)) :=
      contDiff_toLp_three
        (((d.hR.comp contDiff_coord0).mul contDiff_const).neg.mul
          (Real.contDiff_sin.comp (contDiff_const.mul contDiff_coord1)))
        ((contDiff_const.mul ((d.hR.comp contDiff_coord0).mul contDiff_const)).mul
          (Real.contDiff_cos.comp (contDiff_const.mul contDiff_coord1)))
        contDiff_const
    have hmix : ParametricSurface.paramTangent (fun y ↦ ParametricSurface.paramTangent d.surf y 1)
        x 0 = toLp 2 ![-(d.R' (x 0) * d.freq) * Real.sin (d.freq * x 1),
          d.σ * (d.R' (x 0) * d.freq) * Real.cos (d.freq * x 1), 0] := by
      rw [hfun]
      refine paramTangent_zero_of_coords (hcd.differentiable (by simp) x) ?_ ?_ ?_
      · simpa using ((((d.hR' (x 0)).mul_const d.freq).neg).mul_const
          (Real.sin (d.freq * x 1))).congr_deriv (by ring)
      · simpa [mul_assoc] using ((((d.hR' (x 0)).mul_const d.freq).const_mul d.σ).mul_const
          (Real.cos (d.freq * x 1))).congr_deriv (by ring)
      · simpa using hasDerivAt_const (x 0) (0 : ℝ)
    rw [hmix, inner_toLp_three]; ring

private lemma RevData.coeffP_eq (d : RevData) {x : ℝ²} (hx : x ∈ d.U) :
    coeffP d.surf x = 0 := by
  have hev : metricA1 d.surf =ᶠ[𝓝 x] fun y : ℝ² ↦ d.a₁ (y 0) :=
    Filter.eventually_of_mem (d.hU.mem_nhds hx) fun _ hy ↦ d.metricA1_eq hy
  rw [coeffP_def, ffP_def, MinimalSurface.partialY_congr_nhds hev, partialY_of_coord0, zero_div]

private lemma RevData.coeffQ_eq (d : RevData) {x : ℝ²} (hx : x ∈ d.U) :
    coeffQ d.surf x = d.R' (x 0) * d.freq / d.a₁ (x 0) := by
  have hev : metricA2 d.surf =ᶠ[𝓝 x] fun y : ℝ² ↦ d.R (y 0) * d.freq :=
    Filter.eventually_of_mem (d.hU.mem_nhds hx) fun _ hy ↦ d.metricA2_eq hy
  rw [coeffQ_def, ffQ_def, MinimalSurface.partialX_congr_nhds hev,
    partialX_of_coord0 ((d.hR' (x 0)).mul_const d.freq), d.metricA1_eq hx]

private lemma RevData.coeffK0_eq (d : RevData) {x : ℝ²} (hx : x ∈ d.U) :
    coeffK0 d.surf x = -d.σ * d.freq * (d.Z' (x 0) / d.a₁ (x 0)) := by
  have hdiffN : DifferentiableAt ℝ (ParametricSurface.unitNormal d.surf) x :=
    (d.isCurvatureLineOn.contDiffOn_unitNormal.contDiffAt (d.hU.mem_nhds hx)).differentiableAt
      (by norm_num)
  have hpt : (toLp 2 ![x 0, x 1] : ℝ²) = x := by ext i; fin_cases i <;> rfl
  have hmem : (fun t : ℝ ↦ (toLp 2 ![x 0, t] : ℝ²)) ⁻¹' d.U ∈ 𝓝 (x 1) :=
    (continuous_sliceY (x 0)).continuousAt.preimage_mem_nhds (by simpa [hpt] using d.hU.mem_nhds hx)
  have hN_slice (k : Fin 3) :
      (fun t : ℝ ↦ (ParametricSurface.unitNormal d.surf (toLp 2 ![x 0, t])).ofLp k) =ᶠ[𝓝 (x 1)]
        fun t : ℝ ↦ (toLp 2 ![-d.σ * (d.Z' (x 0) / d.a₁ (x 0)) * Real.cos (d.freq * t),
          -(d.Z' (x 0) / d.a₁ (x 0)) * Real.sin (d.freq * t),
          d.σ * (d.R' (x 0) / d.a₁ (x 0))] : ℝ³).ofLp k := by
    filter_upwards [hmem] with t ht
    rw [d.unitNormal_eq ht]; rfl
  have hN1 : ParametricSurface.paramTangent (ParametricSurface.unitNormal d.surf) x 1 =
      toLp 2 ![d.σ * (d.Z' (x 0) / d.a₁ (x 0)) * d.freq * Real.sin (d.freq * x 1),
        -(d.Z' (x 0) / d.a₁ (x 0)) * d.freq * Real.cos (d.freq * x 1), 0] := by
    refine paramTangent_one_of_coords hdiffN ?_ ?_ ?_
    · exact (((hasDerivAt_cos_mul_const d.freq (x 1)).const_mul
        (-d.σ * (d.Z' (x 0) / d.a₁ (x 0)))).congr_deriv (by ring)).congr_of_eventuallyEq
        (hN_slice 0)
    · exact (((hasDerivAt_sin_mul_const d.freq (x 1)).const_mul
        (-(d.Z' (x 0) / d.a₁ (x 0)))).congr_deriv (by ring)).congr_of_eventuallyEq (hN_slice 1)
    · exact (hasDerivAt_const (x 1) (d.σ * (d.R' (x 0) / d.a₁ (x 0)))).congr_of_eventuallyEq
        (hN_slice 2)
  rw [coeffK0_def, hN1, d.unitTan2_at (d.ha₂ x hx), inner_toLp_three]
  linear_combination -d.σ * d.freq * (d.Z' (x 0) / d.a₁ (x 0)) *
    Real.sin_sq_add_cos_sq (d.freq * x 1)

private lemma RevData.coeffH0_eq (d : RevData) {u v : ℝ → ℝ} {u' v' : ℝ}
    (hu : ∀ x ∈ d.U, u (x 0) = d.R' (x 0) / d.a₁ (x 0))
    (hv : ∀ x ∈ d.U, v (x 0) = d.Z' (x 0) / d.a₁ (x 0))
    {x : ℝ²} (hx : x ∈ d.U) (hu' : HasDerivAt u u' (x 0)) (hv' : HasDerivAt v v' (x 0)) :
    coeffH0 d.surf x = d.σ * (u' * v (x 0) - u (x 0) * v') := by
  have hdiffN : DifferentiableAt ℝ (ParametricSurface.unitNormal d.surf) x :=
    (d.isCurvatureLineOn.contDiffOn_unitNormal.contDiffAt (d.hU.mem_nhds hx)).differentiableAt
      (by norm_num)
  have hpt : (toLp 2 ![x 0, x 1] : ℝ²) = x := by ext i; fin_cases i <;> rfl
  have hmem : (fun t : ℝ ↦ (toLp 2 ![t, x 1] : ℝ²)) ⁻¹' d.U ∈ 𝓝 (x 0) :=
    (continuous_sliceX (x 1)).continuousAt.preimage_mem_nhds (by simpa [hpt] using d.hU.mem_nhds hx)
  have hN_slice (k : Fin 3) :
      (fun t : ℝ ↦ (ParametricSurface.unitNormal d.surf (toLp 2 ![t, x 1])).ofLp k) =ᶠ[𝓝 (x 0)]
        fun t : ℝ ↦ (toLp 2 ![-d.σ * v t * Real.cos (d.freq * x 1),
          -v t * Real.sin (d.freq * x 1), d.σ * u t] : ℝ³).ofLp k := by
    filter_upwards [hmem] with t ht
    have hu_t : u t = d.R' t / d.a₁ t := hu (toLp 2 ![t, x 1]) ht
    have hv_t : v t = d.Z' t / d.a₁ t := hv (toLp 2 ![t, x 1]) ht
    have hN := d.unitNormal_eq (x := toLp 2 ![t, x 1]) ht
    have h0 : (toLp 2 ![t, x 1] : ℝ²) 0 = t := rfl
    have h1 : (toLp 2 ![t, x 1] : ℝ²) 1 = x 1 := rfl
    rw [hN, h0, h1, ← hu_t, ← hv_t]
  have hN0 : ParametricSurface.paramTangent (ParametricSurface.unitNormal d.surf) x 0 =
      toLp 2 ![-d.σ * v' * Real.cos (d.freq * x 1), -v' * Real.sin (d.freq * x 1), d.σ * u'] := by
    refine paramTangent_zero_of_coords hdiffN ?_ ?_ ?_
    · exact (((hv'.const_mul (-d.σ)).mul_const (Real.cos (d.freq * x 1))).congr_deriv
        (by ring)).congr_of_eventuallyEq (hN_slice 0)
    · exact (((hv'.neg).mul_const (Real.sin (d.freq * x 1))).congr_deriv
        (by ring)).congr_of_eventuallyEq (hN_slice 1)
    · exact (hu'.const_mul d.σ).congr_of_eventuallyEq (hN_slice 2)
  rw [coeffH0_def, hN0, d.unitTan1_eq hx, ← hu x hx, ← hv x hx, inner_toLp_three]
  linear_combination -d.σ * u (x 0) * v' * Real.cos_sq_add_sin_sq (d.freq * x 1)

end PrivateToolkit

/-! ### 1. Revolution torus (`torusPatch`) and non-umbilical basepoint (`torusPoint`) -/

section TorusPatch

/-- Curvature-line parametrization of the revolution torus of major radius $2$ and minor radius $1$
in $\mathbb{R}^3$,
$r(\alpha, \beta) = ((2 + \cos\beta)\cos\alpha, (2 + \cos\beta)\sin\alpha, \sin\beta)$. -/
def torusPatch (x : ℝ²) : ℝ³ :=
  toLp 2 ![(2 + Real.cos (x 1)) * Real.cos (x 0),
    (2 + Real.cos (x 1)) * Real.sin (x 0), Real.sin (x 1)]

/-- Definitional unfolding of `torusPatch`. -/
theorem torusPatch_def :
    torusPatch = fun x : ℝ² ↦ toLp 2 ![(2 + Real.cos (x 1)) * Real.cos (x 0),
      (2 + Real.cos (x 1)) * Real.sin (x 0), Real.sin (x 1)] := by rfl

/-- Pointwise evaluation of `torusPatch`. -/
@[simp] theorem torusPatch_apply (x : ℝ²) :
    torusPatch x = toLp 2 ![(2 + Real.cos (x 1)) * Real.cos (x 0),
      (2 + Real.cos (x 1)) * Real.sin (x 0), Real.sin (x 1)] := by rfl

/-- Explicit non-umbilical basepoint `(0, π / 3) ∈ ℝ²` on `torusPatch`. -/
def torusPoint : ℝ² := toLp 2 ![0, Real.pi / 3]

/-- Definitional unfolding of `torusPoint`. -/
theorem torusPoint_def : torusPoint = toLp 2 ![0, Real.pi / 3] := by rfl

/-- First coordinate of `torusPoint`. -/
@[simp] theorem torusPoint_zero : torusPoint 0 = 0 := by rfl

/-- Second coordinate of `torusPoint`. -/
@[simp] theorem torusPoint_one : torusPoint 1 = Real.pi / 3 := by rfl

/-- Global real-analytic smoothness (`ContDiff ℝ ⊤`) of `torusPatch`. -/
theorem contDiff_torusPatch : ContDiff ℝ ⊤ torusPatch :=
  contDiff_toLp_three
    ((contDiff_const.add (Real.contDiff_cos.comp contDiff_coord1)).mul
      (Real.contDiff_cos.comp contDiff_coord0))
    ((contDiff_const.add (Real.contDiff_cos.comp contDiff_coord1)).mul
      (Real.contDiff_sin.comp contDiff_coord0))
    (Real.contDiff_sin.comp contDiff_coord1)

private lemma two_add_cos_pos (t : ℝ) : 0 < 2 + Real.cos t := by linarith [Real.neg_one_le_cos t]

private lemma paramTangent_torusPatch_zero (x : ℝ²) :
    ParametricSurface.paramTangent torusPatch x 0 =
      toLp 2 ![-(2 + Real.cos (x 1)) * Real.sin (x 0),
        (2 + Real.cos (x 1)) * Real.cos (x 0), 0] := by
  refine paramTangent_zero_of_coords (contDiff_torusPatch.differentiable (by simp) x) ?_ ?_ ?_
  · simpa [torusPatch] using
      ((Real.hasDerivAt_cos (x 0)).const_mul (2 + Real.cos (x 1))).congr_deriv (by ring)
  · simpa [torusPatch] using (Real.hasDerivAt_sin (x 0)).const_mul (2 + Real.cos (x 1))
  · simpa [torusPatch] using hasDerivAt_const (x 0) (Real.sin (x 1))

private lemma paramTangent_torusPatch_one (x : ℝ²) :
    ParametricSurface.paramTangent torusPatch x 1 =
      toLp 2 ![-Real.sin (x 1) * Real.cos (x 0),
        -Real.sin (x 1) * Real.sin (x 0), Real.cos (x 1)] := by
  refine paramTangent_one_of_coords (contDiff_torusPatch.differentiable (by simp) x) ?_ ?_ ?_
  · simpa [torusPatch] using
      (((Real.hasDerivAt_cos (x 1)).const_add 2).mul_const (Real.cos (x 0))).congr_deriv (by ring)
  · simpa [torusPatch] using
      (((Real.hasDerivAt_cos (x 1)).const_add 2).mul_const (Real.sin (x 0))).congr_deriv (by ring)
  · simpa [torusPatch] using Real.hasDerivAt_sin (x 1)

/-- First metric coefficient $A_1 = 2 + \cos\beta$ of `torusPatch`. -/
theorem metricA1_torusPatch (x : ℝ²) : metricA1 torusPatch x = 2 + Real.cos (x 1) := by
  rw [metricA1_def, paramTangent_torusPatch_zero, norm_toLp_three]
  have hrad : (-(2 + Real.cos (x 1)) * Real.sin (x 0)) ^ 2 +
      ((2 + Real.cos (x 1)) * Real.cos (x 0)) ^ 2 + 0 ^ 2 = (2 + Real.cos (x 1)) ^ 2 := by
    linear_combination (2 + Real.cos (x 1)) ^ 2 * Real.sin_sq_add_cos_sq (x 0)
  rw [hrad, Real.sqrt_sq (two_add_cos_pos (x 1)).le]

/-- Second metric coefficient $A_2 = 1$ of `torusPatch`. -/
theorem metricA2_torusPatch (x : ℝ²) : metricA2 torusPatch x = 1 := by
  rw [metricA2_def, paramTangent_torusPatch_one, norm_toLp_three]
  have hrad : (-Real.sin (x 1) * Real.cos (x 0)) ^ 2 +
      (-Real.sin (x 1) * Real.sin (x 0)) ^ 2 + Real.cos (x 1) ^ 2 = 1 := by
    linear_combination Real.sin (x 1) ^ 2 * Real.cos_sq_add_sin_sq (x 0) +
      Real.sin_sq_add_cos_sq (x 1)
  rw [hrad, Real.sqrt_one]

/-- First unit tangent vector $\mathbf{e}_1$ of `torusPatch`. -/
theorem unitTan1_torusPatch (x : ℝ²) :
    unitTan1 torusPatch x = toLp 2 ![-Real.sin (x 0), Real.cos (x 0), 0] := by
  rw [unitTan1_def, metricA1_torusPatch, paramTangent_torusPatch_zero, smul_toLp_three]
  have hne : 2 + Real.cos (x 1) ≠ 0 := (two_add_cos_pos (x 1)).ne'
  ext k; fin_cases k
  · simp; field_simp [hne]; ring
  · simp; field_simp [hne]
  · simp

/-- Second unit tangent vector $\mathbf{e}_2$ of `torusPatch`. -/
theorem unitTan2_torusPatch (x : ℝ²) :
    unitTan2 torusPatch x =
      toLp 2 ![-Real.sin (x 1) * Real.cos (x 0),
        -Real.sin (x 1) * Real.sin (x 0), Real.cos (x 1)] := by
  rw [unitTan2_def, metricA2_torusPatch, paramTangent_torusPatch_one, inv_one, one_smul]

private lemma normalCross_torusPatch (x : ℝ²) :
    ParametricSurface.normalCross torusPatch x =
      toLp 2 ![(2 + Real.cos (x 1)) * Real.cos (x 1) * Real.cos (x 0),
        (2 + Real.cos (x 1)) * Real.cos (x 1) * Real.sin (x 0),
        (2 + Real.cos (x 1)) * Real.sin (x 1)] := by
  rw [ParametricSurface.normalCross_def, ← InnerProductGeometry.cross3_def,
    paramTangent_torusPatch_zero, paramTangent_torusPatch_one, cross3_toLp_three]
  ext k; fin_cases k
  · simp; ring
  · simp; ring
  · change -(2 + Real.cos (x 1)) * Real.sin (x 0) * (-Real.sin (x 1) * Real.sin (x 0)) -
      (2 + Real.cos (x 1)) * Real.cos (x 0) * (-Real.sin (x 1) * Real.cos (x 0)) =
      (2 + Real.cos (x 1)) * Real.sin (x 1)
    linear_combination (2 + Real.cos (x 1)) * Real.sin (x 1) * Real.sin_sq_add_cos_sq (x 0)

private lemma norm_normalCross_torusPatch (x : ℝ²) :
    ‖ParametricSurface.normalCross torusPatch x‖ = 2 + Real.cos (x 1) := by
  rw [normalCross_torusPatch, norm_toLp_three]
  have hrad : ((2 + Real.cos (x 1)) * Real.cos (x 1) * Real.cos (x 0)) ^ 2 +
      ((2 + Real.cos (x 1)) * Real.cos (x 1) * Real.sin (x 0)) ^ 2 +
      ((2 + Real.cos (x 1)) * Real.sin (x 1)) ^ 2 = (2 + Real.cos (x 1)) ^ 2 := by
    linear_combination (2 + Real.cos (x 1)) ^ 2 * Real.cos (x 1) ^ 2 *
      Real.cos_sq_add_sin_sq (x 0) + (2 + Real.cos (x 1)) ^ 2 * Real.cos_sq_add_sin_sq (x 1)
  rw [hrad, Real.sqrt_sq (two_add_cos_pos (x 1)).le]

/-- Outward unit normal vector $\mathbf{N}$ of `torusPatch`. -/
theorem unitNormal_torusPatch (x : ℝ²) :
    ParametricSurface.unitNormal torusPatch x =
      toLp 2 ![Real.cos (x 1) * Real.cos (x 0),
        Real.cos (x 1) * Real.sin (x 0), Real.sin (x 1)] := by
  rw [ParametricSurface.unitNormal_def, norm_normalCross_torusPatch,
    normalCross_torusPatch, smul_toLp_three]
  have hne : 2 + Real.cos (x 1) ≠ 0 := (two_add_cos_pos (x 1)).ne'
  ext k; fin_cases k <;> simp <;> field_simp [hne]

/-- `torusPatch` is a global curvature-line surface on `Set.univ`. -/
theorem isCurvatureLineOn_torusPatch : IsCurvatureLineOn torusPatch Set.univ := by
  rw [isCurvatureLineOn_iff]
  refine ⟨isOpen_univ, (contDiff_torusPatch.of_le le_top).contDiffOn,
    fun x _ ↦ ?_, fun x _ ↦ ?_, fun x _ ↦ ?_⟩
  · intro h0; have hn := norm_normalCross_torusPatch x; rw [h0, norm_zero] at hn
    exact (two_add_cos_pos (x 1)).ne hn
  · rw [ParametricSurface.firstFundForm_apply, paramTangent_torusPatch_zero,
      paramTangent_torusPatch_one, inner_toLp_three]; ring
  · rw [ParametricSurface.secondFundFormMat_apply, ParametricSurface.paramSecondDeriv_def,
      ← ParametricSurface.paramTangent_def, unitNormal_torusPatch]
    have hfun : (fun y ↦ ParametricSurface.paramTangent torusPatch y 1) =
        fun y ↦ toLp 2 ![-Real.sin (y 1) * Real.cos (y 0),
          -Real.sin (y 1) * Real.sin (y 0), Real.cos (y 1)] := funext paramTangent_torusPatch_one
    have hcd : ContDiff ℝ ⊤ (fun y : ℝ² ↦ (toLp 2 ![-Real.sin (y 1) * Real.cos (y 0),
        -Real.sin (y 1) * Real.sin (y 0), Real.cos (y 1)] : ℝ³)) :=
      contDiff_toLp_three
        ((Real.contDiff_sin.comp contDiff_coord1).neg.mul (Real.contDiff_cos.comp contDiff_coord0))
        ((Real.contDiff_sin.comp contDiff_coord1).neg.mul (Real.contDiff_sin.comp contDiff_coord0))
        (Real.contDiff_cos.comp contDiff_coord1)
    have hmix : ParametricSurface.paramTangent
        (fun y ↦ ParametricSurface.paramTangent torusPatch y 1) x 0 =
        toLp 2 ![Real.sin (x 1) * Real.sin (x 0), -Real.sin (x 1) * Real.cos (x 0), 0] := by
      rw [hfun]
      refine paramTangent_zero_of_coords (hcd.differentiable (by simp) x) ?_ ?_ ?_
      · simpa using ((Real.hasDerivAt_cos (x 0)).const_mul (-Real.sin (x 1))).congr_deriv (by ring)
      · simpa using (Real.hasDerivAt_sin (x 0)).const_mul (-Real.sin (x 1))
      · simpa using hasDerivAt_const (x 0) (Real.cos (x 1))
    rw [hmix, inner_toLp_three]; ring

/-- Connection coefficient $p = -\sin\beta$ of `torusPatch`. -/
theorem coeffP_torusPatch (x : ℝ²) : coeffP torusPatch x = -Real.sin (x 1) := by
  have hA1 : metricA1 torusPatch = fun y : ℝ² ↦ 2 + Real.cos (y 1) := funext metricA1_torusPatch
  rw [coeffP_def, ffP_def, hA1, metricA2_torusPatch, div_one,
    partialY_of_coord1 ((Real.hasDerivAt_cos (x 1)).const_add 2)]

/-- Connection coefficient $q = 0$ of `torusPatch`. -/
theorem coeffQ_torusPatch (x : ℝ²) : coeffQ torusPatch x = 0 := by
  have hA2 : metricA2 torusPatch = fun _ : ℝ² ↦ (1 : ℝ) := funext metricA2_torusPatch
  rw [coeffQ_def, ffQ_def, hA2, MinimalSurface.partialX_const, zero_div]

/-- First Weingarten coefficient $H_\circ = \cos\beta$ of `torusPatch`. -/
theorem coeffH0_torusPatch (x : ℝ²) : coeffH0 torusPatch x = Real.cos (x 1) := by
  have hN : ParametricSurface.unitNormal torusPatch =
      fun y : ℝ² ↦ toLp 2 ![Real.cos (y 1) * Real.cos (y 0),
        Real.cos (y 1) * Real.sin (y 0), Real.sin (y 1)] := funext unitNormal_torusPatch
  have hd : DifferentiableAt ℝ (ParametricSurface.unitNormal torusPatch) x :=
    (isCurvatureLineOn_torusPatch.contDiffOn_unitNormal.contDiffAt
      (isOpen_univ.mem_nhds (mem_univ x))).differentiableAt (by norm_num)
  have hN0 : ParametricSurface.paramTangent (ParametricSurface.unitNormal torusPatch) x 0 =
      toLp 2 ![-Real.cos (x 1) * Real.sin (x 0), Real.cos (x 1) * Real.cos (x 0), 0] := by
    refine paramTangent_zero_of_coords hd ?_ ?_ ?_
    · simpa [hN] using
        ((Real.hasDerivAt_cos (x 0)).const_mul (Real.cos (x 1))).congr_deriv (by ring)
    · simpa [hN] using (Real.hasDerivAt_sin (x 0)).const_mul (Real.cos (x 1))
    · simpa [hN] using hasDerivAt_const (x 0) (Real.sin (x 1))
  rw [coeffH0_def, hN0, unitTan1_torusPatch, inner_toLp_three]
  linear_combination Real.cos (x 1) * Real.sin_sq_add_cos_sq (x 0)

/-- Second Weingarten coefficient $K_\circ = 1$ of `torusPatch`. -/
theorem coeffK0_torusPatch (x : ℝ²) : coeffK0 torusPatch x = 1 := by
  have hN : ParametricSurface.unitNormal torusPatch =
      fun y : ℝ² ↦ toLp 2 ![Real.cos (y 1) * Real.cos (y 0),
        Real.cos (y 1) * Real.sin (y 0), Real.sin (y 1)] := funext unitNormal_torusPatch
  have hd : DifferentiableAt ℝ (ParametricSurface.unitNormal torusPatch) x :=
    (isCurvatureLineOn_torusPatch.contDiffOn_unitNormal.contDiffAt
      (isOpen_univ.mem_nhds (mem_univ x))).differentiableAt (by norm_num)
  have hN1 : ParametricSurface.paramTangent (ParametricSurface.unitNormal torusPatch) x 1 =
      toLp 2 ![-Real.sin (x 1) * Real.cos (x 0),
        -Real.sin (x 1) * Real.sin (x 0), Real.cos (x 1)] := by
    refine paramTangent_one_of_coords hd ?_ ?_ ?_
    · simpa [hN] using
        ((Real.hasDerivAt_cos (x 1)).mul_const (Real.cos (x 0))).congr_deriv (by ring)
    · simpa [hN] using
        ((Real.hasDerivAt_cos (x 1)).mul_const (Real.sin (x 0))).congr_deriv (by ring)
    · simpa [hN] using Real.hasDerivAt_sin (x 1)
  rw [coeffK0_def, hN1, unitTan2_torusPatch, inner_toLp_three]
  linear_combination Real.sin (x 1) ^ 2 * Real.cos_sq_add_sin_sq (x 0) +
    Real.sin_sq_add_cos_sq (x 1)

/-- First principal curvature $\kappa_1 = -\cos\beta / (2 + \cos\beta)$ of `torusPatch`. -/
theorem principalCurv1_torusPatch (x : ℝ²) :
    principalCurv1 torusPatch x = -Real.cos (x 1) / (2 + Real.cos (x 1)) := by
  rw [principalCurv1_def, coeffH0_torusPatch, metricA1_torusPatch]

/-- Second principal curvature $\kappa_2 = -1$ of `torusPatch`. -/
theorem principalCurv2_torusPatch (x : ℝ²) : principalCurv2 torusPatch x = -1 := by
  rw [principalCurv2_def, coeffK0_torusPatch, metricA2_torusPatch, div_one]

/-- First principal curvature radius $R_1 = (2 + \cos\beta) / \cos\beta$ of `torusPatch`. -/
theorem curvRadius1_torusPatch (x : ℝ²) :
    curvRadius1 torusPatch x = (2 + Real.cos (x 1)) / Real.cos (x 1) := by
  rw [curvRadius1_def, metricA1_torusPatch, coeffH0_torusPatch]

/-- Second principal curvature radius $R_2 = 1$ of `torusPatch`. -/
theorem curvRadius2_torusPatch (x : ℝ²) : curvRadius2 torusPatch x = 1 := by
  rw [curvRadius2_def, metricA2_torusPatch, coeffK0_torusPatch, div_one]

/-- Mean curvature $\mathcal{H} = -(1 + \cos\beta) / (2 + \cos\beta)$ of `torusPatch`. -/
theorem meanCurvature_torusPatch (x : ℝ²) :
    ParametricSurface.meanCurvature torusPatch x =
      -(1 + Real.cos (x 1)) / (2 + Real.cos (x 1)) := by
  rw [isCurvatureLineOn_torusPatch.meanCurvature_eq_half_add (mem_univ x),
    principalCurv1_torusPatch, principalCurv2_torusPatch]
  have hne : 2 + Real.cos (x 1) ≠ 0 := (two_add_cos_pos (x 1)).ne'
  field_simp [hne]; ring

/-- Gaussian curvature $\mathcal{K} = \cos\beta / (2 + \cos\beta)$ of `torusPatch`. -/
theorem gaussCurvature_torusPatch (x : ℝ²) :
    ParametricSurface.gaussCurvature torusPatch x = Real.cos (x 1) / (2 + Real.cos (x 1)) := by
  rw [isCurvatureLineOn_torusPatch.gaussCurvature_eq_mul (mem_univ x),
    principalCurv1_torusPatch, principalCurv2_torusPatch]; ring

/-- Evaluation of $A_1$ at `torusPoint`: $A_1 = 5 / 2$. -/
theorem metricA1_torusPatch_torusPoint : metricA1 torusPatch torusPoint = 5 / 2 := by
  rw [metricA1_torusPatch, torusPoint_one, Real.cos_pi_div_three]; norm_num

/-- Evaluation of $A_2$ at `torusPoint`: $A_2 = 1$. -/
theorem metricA2_torusPatch_torusPoint : metricA2 torusPatch torusPoint = 1 :=
  metricA2_torusPatch torusPoint

/-- Evaluation of $p$ at `torusPoint`: $p = -\sqrt{3} / 2$. -/
theorem coeffP_torusPatch_torusPoint : coeffP torusPatch torusPoint = -Real.sqrt 3 / 2 := by
  rw [coeffP_torusPatch, torusPoint_one, Real.sin_pi_div_three]; ring

/-- Non-vanishing of $p$ at `torusPoint`. -/
theorem coeffP_torusPatch_torusPoint_ne_zero : coeffP torusPatch torusPoint ≠ 0 := by
  rw [coeffP_torusPatch_torusPoint]
  exact div_ne_zero (neg_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne') two_ne_zero

/-- Evaluation of $q$ at `torusPoint`: $q = 0$. -/
theorem coeffQ_torusPatch_torusPoint : coeffQ torusPatch torusPoint = 0 :=
  coeffQ_torusPatch torusPoint

/-- Evaluation of $H_\circ$ at `torusPoint`: $H_\circ = 1 / 2$. -/
theorem coeffH0_torusPatch_torusPoint : coeffH0 torusPatch torusPoint = 1 / 2 := by
  rw [coeffH0_torusPatch, torusPoint_one, Real.cos_pi_div_three]

/-- Non-vanishing of $H_\circ$ at `torusPoint`. -/
theorem coeffH0_torusPatch_torusPoint_ne_zero : coeffH0 torusPatch torusPoint ≠ 0 := by
  rw [coeffH0_torusPatch_torusPoint]; norm_num

/-- Evaluation of $K_\circ$ at `torusPoint`: $K_\circ = 1$. -/
theorem coeffK0_torusPatch_torusPoint : coeffK0 torusPatch torusPoint = 1 :=
  coeffK0_torusPatch torusPoint

/-- Non-vanishing of $K_\circ$ at `torusPoint`. -/
theorem coeffK0_torusPatch_torusPoint_ne_zero : coeffK0 torusPatch torusPoint ≠ 0 := by
  rw [coeffK0_torusPatch_torusPoint]; norm_num

/-- Evaluation of $\kappa_1$ at `torusPoint`: $\kappa_1 = -1 / 5$. -/
theorem principalCurv1_torusPatch_torusPoint : principalCurv1 torusPatch torusPoint = -1 / 5 := by
  rw [principalCurv1_torusPatch, torusPoint_one, Real.cos_pi_div_three]; norm_num

/-- Evaluation of $\kappa_2$ at `torusPoint`: $\kappa_2 = -1$. -/
theorem principalCurv2_torusPatch_torusPoint : principalCurv2 torusPatch torusPoint = -1 :=
  principalCurv2_torusPatch torusPoint

/-- Evaluation of $R_1$ at `torusPoint`: $R_1 = 5$. -/
theorem curvRadius1_torusPatch_torusPoint : curvRadius1 torusPatch torusPoint = 5 := by
  rw [curvRadius1_torusPatch, torusPoint_one, Real.cos_pi_div_three]; norm_num

/-- Evaluation of $R_2$ at `torusPoint`: $R_2 = 1$. -/
theorem curvRadius2_torusPatch_torusPoint : curvRadius2 torusPatch torusPoint = 1 :=
  curvRadius2_torusPatch torusPoint

/-- `torusPatch` is non-umbilical at `torusPoint`: $R_1 \neq R_2$. -/
theorem curvRadius1_ne_curvRadius2_torusPatch_torusPoint :
    curvRadius1 torusPatch torusPoint ≠ curvRadius2 torusPatch torusPoint := by
  rw [curvRadius1_torusPatch_torusPoint, curvRadius2_torusPatch_torusPoint]; norm_num

/-- Evaluation of mean curvature at `torusPoint`: $\mathcal{H} = -3 / 5$. -/
theorem meanCurvature_torusPatch_torusPoint :
    ParametricSurface.meanCurvature torusPatch torusPoint = -3 / 5 := by
  rw [meanCurvature_torusPatch, torusPoint_one, Real.cos_pi_div_three]; norm_num

/-- Non-vanishing of mean curvature at `torusPoint`. -/
theorem meanCurvature_torusPatch_torusPoint_ne_zero :
    ParametricSurface.meanCurvature torusPatch torusPoint ≠ 0 := by
  rw [meanCurvature_torusPatch_torusPoint]; norm_num

/-- Evaluation of Gaussian curvature at `torusPoint`: $\mathcal{K} = 1 / 5$. -/
theorem gaussCurvature_torusPatch_torusPoint :
    ParametricSurface.gaussCurvature torusPatch torusPoint = 1 / 5 := by
  rw [gaussCurvature_torusPatch, torusPoint_one, Real.cos_pi_div_three]; norm_num

end TorusPatch

/-! ### 2. Catenoid (`catenoidPatch`): minimal surface in conformal curvature-line coordinates -/

section CatenoidPatch

/-- Conformal curvature-line parametrization of the catenoid in $\mathbb{R}^3$,
$r(\alpha, \beta) = (\cosh\alpha \cos\beta, \cosh\alpha \sin\beta, \alpha)$. -/
def catenoidPatch (x : ℝ²) : ℝ³ :=
  toLp 2 ![Real.cosh (x 0) * Real.cos (x 1), Real.cosh (x 0) * Real.sin (x 1), x 0]

/-- Definitional unfolding of `catenoidPatch`. -/
theorem catenoidPatch_def :
    catenoidPatch = fun x : ℝ² ↦
      toLp 2 ![Real.cosh (x 0) * Real.cos (x 1), Real.cosh (x 0) * Real.sin (x 1), x 0] := by rfl

/-- Pointwise evaluation of `catenoidPatch`. -/
@[simp] theorem catenoidPatch_apply (x : ℝ²) :
    catenoidPatch x =
      toLp 2 ![Real.cosh (x 0) * Real.cos (x 1), Real.cosh (x 0) * Real.sin (x 1), x 0] := by rfl

private def catenoidRevData : RevData where
  R := Real.cosh; Z := id; R' := Real.sinh; Z' := fun _ ↦ 1; a₁ := Real.cosh
  freq := 1; σ := 1; U := Set.univ; hU := isOpen_univ
  hR := Real.contDiff_cosh; hZ := contDiff_id
  hR' := Real.hasDerivAt_cosh; hZ' := hasDerivAt_id'; hσ := by norm_num
  ha₁ := fun x _ ↦ Real.cosh_pos (x 0)
  ha₂ := fun x _ ↦ by simpa using Real.cosh_pos (x 0)
  hsq := fun x _ ↦ by linarith [Real.cosh_sq_sub_sinh_sq (x 0)]

private lemma catenoidPatch_eq_rev : catenoidPatch = catenoidRevData.surf := by
  funext x; simp [catenoidPatch, RevData.surf, catenoidRevData]

/-- Global real-analytic smoothness (`ContDiff ℝ ⊤`) of `catenoidPatch`. -/
theorem contDiff_catenoidPatch : ContDiff ℝ ⊤ catenoidPatch := by
  rw [catenoidPatch_eq_rev]; exact catenoidRevData.contDiff

/-- `catenoidPatch` is a global curvature-line surface on `Set.univ`. -/
theorem isCurvatureLineOn_catenoidPatch : IsCurvatureLineOn catenoidPatch Set.univ := by
  rw [catenoidPatch_eq_rev]; exact catenoidRevData.isCurvatureLineOn

/-- First metric coefficient $A_1 = \cosh\alpha$ of `catenoidPatch`. -/
theorem metricA1_catenoidPatch (x : ℝ²) : metricA1 catenoidPatch x = Real.cosh (x 0) := by
  rw [catenoidPatch_eq_rev]; exact catenoidRevData.metricA1_eq (mem_univ x)

/-- Second metric coefficient $A_2 = \cosh\alpha$ of `catenoidPatch`. -/
theorem metricA2_catenoidPatch (x : ℝ²) : metricA2 catenoidPatch x = Real.cosh (x 0) := by
  rw [catenoidPatch_eq_rev]
  simpa [catenoidRevData] using catenoidRevData.metricA2_eq (mem_univ x)

/-- Conformal metric relation $A_1 = e^u$ for `catenoidPatch` with `catenoidConformalFactor`. -/
theorem metricA1_catenoidPatch_eq_exp (x : ℝ²) :
    metricA1 catenoidPatch x = Real.exp (catenoidConformalFactor x) := by
  rw [metricA1_catenoidPatch, exp_catenoidConformalFactor]

/-- Conformal metric relation $A_2 = e^u$ for `catenoidPatch` with `catenoidConformalFactor`. -/
theorem metricA2_catenoidPatch_eq_exp (x : ℝ²) :
    metricA2 catenoidPatch x = Real.exp (catenoidConformalFactor x) := by
  rw [metricA2_catenoidPatch, exp_catenoidConformalFactor]

/-- First unit tangent vector $\mathbf{e}_1$ of `catenoidPatch`. -/
theorem unitTan1_catenoidPatch (x : ℝ²) :
    unitTan1 catenoidPatch x =
      toLp 2 ![Real.tanh (x 0) * Real.cos (x 1),
        Real.tanh (x 0) * Real.sin (x 1), (Real.cosh (x 0))⁻¹] := by
  rw [catenoidPatch_eq_rev]
  simpa [catenoidRevData, Real.tanh_eq_sinh_div_cosh] using
    catenoidRevData.unitTan1_eq (mem_univ x)

/-- Second unit tangent vector $\mathbf{e}_2$ of `catenoidPatch`. -/
theorem unitTan2_catenoidPatch (x : ℝ²) :
    unitTan2 catenoidPatch x = toLp 2 ![-Real.sin (x 1), Real.cos (x 1), 0] := by
  rw [catenoidPatch_eq_rev]
  simpa [catenoidRevData] using catenoidRevData.unitTan2_at (catenoidRevData.ha₂ x (mem_univ x))

/-- Unit normal vector $\mathbf{N}$ of `catenoidPatch`. -/
theorem unitNormal_catenoidPatch (x : ℝ²) :
    ParametricSurface.unitNormal catenoidPatch x =
      toLp 2 ![-(Real.cosh (x 0))⁻¹ * Real.cos (x 1),
        -(Real.cosh (x 0))⁻¹ * Real.sin (x 1), Real.tanh (x 0)] := by
  rw [catenoidPatch_eq_rev]
  simpa [catenoidRevData, Real.tanh_eq_sinh_div_cosh] using
    catenoidRevData.unitNormal_eq (mem_univ x)

/-- Connection coefficient $p = 0$ of `catenoidPatch`. -/
theorem coeffP_catenoidPatch (x : ℝ²) : coeffP catenoidPatch x = 0 := by
  rw [catenoidPatch_eq_rev]; exact catenoidRevData.coeffP_eq (mem_univ x)

/-- Connection coefficient $q = \tanh\alpha$ of `catenoidPatch`. -/
theorem coeffQ_catenoidPatch (x : ℝ²) : coeffQ catenoidPatch x = Real.tanh (x 0) := by
  rw [catenoidPatch_eq_rev]
  simpa [catenoidRevData, Real.tanh_eq_sinh_div_cosh] using catenoidRevData.coeffQ_eq (mem_univ x)

/-- First Weingarten coefficient $H_\circ = (\cosh\alpha)^{-1}$ of `catenoidPatch`. -/
theorem coeffH0_catenoidPatch (x : ℝ²) : coeffH0 catenoidPatch x = (Real.cosh (x 0))⁻¹ := by
  rw [catenoidPatch_eq_rev,
    catenoidRevData.coeffH0_eq (u := Real.tanh) (v := fun t ↦ (Real.cosh t)⁻¹)
      (fun y _ ↦ Real.tanh_eq_sinh_div_cosh (y 0)) (fun y _ ↦ (one_div _).symm)
      (mem_univ x) (hasDerivAt_tanh (x 0)) (hasDerivAt_inv_cosh (x 0)),
    Real.tanh_eq_sinh_div_cosh]
  have hc := Real.cosh_sq_sub_sinh_sq (x 0)
  dsimp only [catenoidRevData]; field_simp [(Real.cosh_pos (x 0)).ne']; linarith

/-- Second Weingarten coefficient $K_\circ = -(\cosh\alpha)^{-1}$ of `catenoidPatch`. -/
theorem coeffK0_catenoidPatch (x : ℝ²) : coeffK0 catenoidPatch x = -(Real.cosh (x 0))⁻¹ := by
  rw [catenoidPatch_eq_rev]
  simpa [catenoidRevData] using catenoidRevData.coeffK0_eq (mem_univ x)

/-- Conformal Weingarten relation $H_\circ = e^{-u}$ for `catenoidPatch`. -/
theorem coeffH0_catenoidPatch_eq_exp (x : ℝ²) :
    coeffH0 catenoidPatch x = Real.exp (-catenoidConformalFactor x) := by
  rw [coeffH0_catenoidPatch, Real.exp_neg, exp_catenoidConformalFactor]

/-- Conformal Weingarten relation $K_\circ = -e^{-u}$ for `catenoidPatch`. -/
theorem coeffK0_catenoidPatch_eq_exp (x : ℝ²) :
    coeffK0 catenoidPatch x = -Real.exp (-catenoidConformalFactor x) := by
  rw [coeffK0_catenoidPatch, Real.exp_neg, exp_catenoidConformalFactor]

/-- First principal curvature $\kappa_1 = -(\cosh\alpha)^{-2}$ of `catenoidPatch`. -/
theorem principalCurv1_catenoidPatch (x : ℝ²) :
    principalCurv1 catenoidPatch x = -(Real.cosh (x 0) ^ 2)⁻¹ := by
  rw [principalCurv1_def, coeffH0_catenoidPatch, metricA1_catenoidPatch]
  field_simp [(Real.cosh_pos (x 0)).ne']

/-- Second principal curvature $\kappa_2 = (\cosh\alpha)^{-2}$ of `catenoidPatch`. -/
theorem principalCurv2_catenoidPatch (x : ℝ²) :
    principalCurv2 catenoidPatch x = (Real.cosh (x 0) ^ 2)⁻¹ := by
  rw [principalCurv2_def, coeffK0_catenoidPatch, metricA2_catenoidPatch]
  field_simp [(Real.cosh_pos (x 0)).ne']

/-- First principal curvature radius $R_1 = \cosh^2\alpha$ of `catenoidPatch`. -/
theorem curvRadius1_catenoidPatch (x : ℝ²) : curvRadius1 catenoidPatch x = Real.cosh (x 0) ^ 2 := by
  rw [curvRadius1_def, metricA1_catenoidPatch, coeffH0_catenoidPatch, div_inv_eq_mul, sq]

/-- Second principal curvature radius $R_2 = -\cosh^2\alpha$ of `catenoidPatch`. -/
theorem curvRadius2_catenoidPatch (x : ℝ²) :
    curvRadius2 catenoidPatch x = -(Real.cosh (x 0) ^ 2) := by
  rw [curvRadius2_def, metricA2_catenoidPatch, coeffK0_catenoidPatch, div_neg, div_inv_eq_mul, sq]

/-- Minimality of `catenoidPatch`: $\mathcal{H} = 0$ everywhere on $\mathbb{R}^2$. -/
theorem meanCurvature_catenoidPatch (x : ℝ²) :
    ParametricSurface.meanCurvature catenoidPatch x = 0 := by
  rw [isCurvatureLineOn_catenoidPatch.meanCurvature_eq_half_add (mem_univ x),
    principalCurv1_catenoidPatch, principalCurv2_catenoidPatch]; ring

/-- Gaussian curvature $\mathcal{K} = -1 / \cosh^4\alpha$ of `catenoidPatch`. -/
theorem gaussCurvature_catenoidPatch (x : ℝ²) :
    ParametricSurface.gaussCurvature catenoidPatch x = -1 / Real.cosh (x 0) ^ 4 := by
  rw [isCurvatureLineOn_catenoidPatch.gaussCurvature_eq_mul (mem_univ x),
    principalCurv1_catenoidPatch, principalCurv2_catenoidPatch]
  field_simp [(Real.cosh_pos (x 0)).ne']

end CatenoidPatch

/-! ### 3. CMC circular cylinder (`cmcCylinderPatch`) -/

section CMCCylinderPatch

/-- Conformal curvature-line parametrization of a circular cylinder of constant mean curvature `cH`
in $\mathbb{R}^3$,
$r(\alpha, \beta) = ((2\mathcal{H})^{-1}\cos(2\mathcal{H}\beta),
(2\mathcal{H})^{-1}\sin(2\mathcal{H}\beta), \alpha)$. -/
def cmcCylinderPatch (cH : ℝ) (x : ℝ²) : ℝ³ :=
  toLp 2 ![(2 * cH)⁻¹ * Real.cos (2 * cH * x 1),
    (2 * cH)⁻¹ * Real.sin (2 * cH * x 1), x 0]

/-- Definitional unfolding of `cmcCylinderPatch`. -/
theorem cmcCylinderPatch_def (cH : ℝ) :
    cmcCylinderPatch cH = fun x : ℝ² ↦
      toLp 2 ![(2 * cH)⁻¹ * Real.cos (2 * cH * x 1),
        (2 * cH)⁻¹ * Real.sin (2 * cH * x 1), x 0] := by rfl

/-- Pointwise evaluation of `cmcCylinderPatch`. -/
@[simp] theorem cmcCylinderPatch_apply (cH : ℝ) (x : ℝ²) :
    cmcCylinderPatch cH x =
      toLp 2 ![(2 * cH)⁻¹ * Real.cos (2 * cH * x 1),
        (2 * cH)⁻¹ * Real.sin (2 * cH * x 1), x 0] := by rfl

private lemma cmcCylinder_radius_mul {cH : ℝ} (hcH : cH ≠ 0) : (2 * cH)⁻¹ * (2 * cH) = 1 :=
  inv_mul_cancel₀ (mul_ne_zero two_ne_zero hcH)

private def cmcCylinderRevData {cH : ℝ} (hcH : cH ≠ 0) : RevData where
  R := fun _ ↦ (2 * cH)⁻¹; Z := id; R' := fun _ ↦ 0; Z' := fun _ ↦ 1; a₁ := fun _ ↦ 1
  freq := 2 * cH; σ := 1; U := Set.univ; hU := isOpen_univ
  hR := contDiff_const; hZ := contDiff_id
  hR' := fun t ↦ hasDerivAt_const t (2 * cH)⁻¹; hZ' := hasDerivAt_id'; hσ := by norm_num
  ha₁ := fun _ _ ↦ zero_lt_one
  ha₂ := fun _ _ ↦ by rw [cmcCylinder_radius_mul hcH]; exact zero_lt_one
  hsq := fun _ _ ↦ by norm_num

private lemma cmcCylinderPatch_eq_rev {cH : ℝ} (hcH : cH ≠ 0) :
    cmcCylinderPatch cH = (cmcCylinderRevData hcH).surf := by
  funext x; simp [cmcCylinderPatch, RevData.surf, cmcCylinderRevData]

/-- Global real-analytic smoothness (`ContDiff ℝ ⊤`) of `cmcCylinderPatch cH`. -/
theorem contDiff_cmcCylinderPatch (cH : ℝ) : ContDiff ℝ ⊤ (cmcCylinderPatch cH) :=
  contDiff_toLp_three
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_coord1)))
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_coord1)))
    contDiff_coord0

/-- For every `cH ≠ 0`, `cmcCylinderPatch cH` is a global curvature-line surface on `Set.univ`. -/
theorem isCurvatureLineOn_cmcCylinderPatch {cH : ℝ} (hcH : cH ≠ 0) :
    IsCurvatureLineOn (cmcCylinderPatch cH) Set.univ := by
  rw [cmcCylinderPatch_eq_rev hcH]; exact (cmcCylinderRevData hcH).isCurvatureLineOn

/-- First metric coefficient $A_1 = 1$ of `cmcCylinderPatch cH` for `cH ≠ 0`. -/
theorem metricA1_cmcCylinderPatch {cH : ℝ} (hcH : cH ≠ 0) (x : ℝ²) :
    metricA1 (cmcCylinderPatch cH) x = 1 := by
  rw [cmcCylinderPatch_eq_rev hcH]; exact (cmcCylinderRevData hcH).metricA1_eq (mem_univ x)

/-- Second metric coefficient $A_2 = 1$ of `cmcCylinderPatch cH` for `cH ≠ 0`. -/
theorem metricA2_cmcCylinderPatch {cH : ℝ} (hcH : cH ≠ 0) (x : ℝ²) :
    metricA2 (cmcCylinderPatch cH) x = 1 := by
  rw [cmcCylinderPatch_eq_rev hcH, (cmcCylinderRevData hcH).metricA2_eq (mem_univ x)]
  exact cmcCylinder_radius_mul hcH

/-- First unit tangent vector $\mathbf{e}_1 = (0, 0, 1)$ of `cmcCylinderPatch cH`. -/
theorem unitTan1_cmcCylinderPatch {cH : ℝ} (hcH : cH ≠ 0) (x : ℝ²) :
    unitTan1 (cmcCylinderPatch cH) x = toLp 2 ![0, 0, 1] := by
  rw [cmcCylinderPatch_eq_rev hcH]
  simpa [cmcCylinderRevData] using (cmcCylinderRevData hcH).unitTan1_eq (mem_univ x)

/-- Second unit tangent vector $\mathbf{e}_2$ of `cmcCylinderPatch cH`. -/
theorem unitTan2_cmcCylinderPatch {cH : ℝ} (hcH : cH ≠ 0) (x : ℝ²) :
    unitTan2 (cmcCylinderPatch cH) x =
      toLp 2 ![-Real.sin (2 * cH * x 1), Real.cos (2 * cH * x 1), 0] := by
  rw [cmcCylinderPatch_eq_rev hcH]
  simpa [cmcCylinderRevData] using
    (cmcCylinderRevData hcH).unitTan2_at ((cmcCylinderRevData hcH).ha₂ x (mem_univ x))

/-- Inward unit normal vector $\mathbf{N}$ of `cmcCylinderPatch cH`. -/
theorem unitNormal_cmcCylinderPatch {cH : ℝ} (hcH : cH ≠ 0) (x : ℝ²) :
    ParametricSurface.unitNormal (cmcCylinderPatch cH) x =
      toLp 2 ![-Real.cos (2 * cH * x 1), -Real.sin (2 * cH * x 1), 0] := by
  rw [cmcCylinderPatch_eq_rev hcH]
  simpa [cmcCylinderRevData] using (cmcCylinderRevData hcH).unitNormal_eq (mem_univ x)

/-- Connection coefficient $p = 0$ of `cmcCylinderPatch cH`. -/
theorem coeffP_cmcCylinderPatch {cH : ℝ} (hcH : cH ≠ 0) (x : ℝ²) :
    coeffP (cmcCylinderPatch cH) x = 0 := by
  rw [cmcCylinderPatch_eq_rev hcH]; exact (cmcCylinderRevData hcH).coeffP_eq (mem_univ x)

/-- Connection coefficient $q = 0$ of `cmcCylinderPatch cH`. -/
theorem coeffQ_cmcCylinderPatch {cH : ℝ} (hcH : cH ≠ 0) (x : ℝ²) :
    coeffQ (cmcCylinderPatch cH) x = 0 := by
  rw [cmcCylinderPatch_eq_rev hcH]
  simpa [cmcCylinderRevData] using (cmcCylinderRevData hcH).coeffQ_eq (mem_univ x)

/-- First Weingarten coefficient $H_\circ = 0 = -2\mathcal{H}\sinh 0$ of `cmcCylinderPatch cH`. -/
theorem coeffH0_cmcCylinderPatch {cH : ℝ} (hcH : cH ≠ 0) (x : ℝ²) :
    coeffH0 (cmcCylinderPatch cH) x = 0 := by
  rw [cmcCylinderPatch_eq_rev hcH,
    (cmcCylinderRevData hcH).coeffH0_eq (u := fun _ ↦ (0 : ℝ)) (v := fun _ ↦ (1 : ℝ))
      (fun _ _ ↦ by dsimp [cmcCylinderRevData]; norm_num)
      (fun _ _ ↦ by dsimp [cmcCylinderRevData]; norm_num) (mem_univ x)
      (hasDerivAt_const (x 0) (0 : ℝ)) (hasDerivAt_const (x 0) (1 : ℝ))]
  dsimp [cmcCylinderRevData]; norm_num

/-- Second Weingarten coefficient $K_\circ = -2\mathcal{H} = -2\mathcal{H}\cosh 0$ of
`cmcCylinderPatch cH`. -/
theorem coeffK0_cmcCylinderPatch {cH : ℝ} (hcH : cH ≠ 0) (x : ℝ²) :
    coeffK0 (cmcCylinderPatch cH) x = -2 * cH := by
  rw [cmcCylinderPatch_eq_rev hcH, (cmcCylinderRevData hcH).coeffK0_eq (mem_univ x)]
  dsimp [cmcCylinderRevData]; ring

/-- First principal curvature $\kappa_1 = 0$ of `cmcCylinderPatch cH`. -/
theorem principalCurv1_cmcCylinderPatch {cH : ℝ} (hcH : cH ≠ 0) (x : ℝ²) :
    principalCurv1 (cmcCylinderPatch cH) x = 0 := by
  rw [principalCurv1_def, coeffH0_cmcCylinderPatch hcH, metricA1_cmcCylinderPatch hcH]; norm_num

/-- Second principal curvature $\kappa_2 = 2\mathcal{H}$ of `cmcCylinderPatch cH`. -/
theorem principalCurv2_cmcCylinderPatch {cH : ℝ} (hcH : cH ≠ 0) (x : ℝ²) :
    principalCurv2 (cmcCylinderPatch cH) x = 2 * cH := by
  rw [principalCurv2_def, coeffK0_cmcCylinderPatch hcH, metricA2_cmcCylinderPatch hcH]; ring

/-- Second principal curvature radius $R_2 = -(2\mathcal{H})^{-1}$ of `cmcCylinderPatch cH`. -/
theorem curvRadius2_cmcCylinderPatch {cH : ℝ} (hcH : cH ≠ 0) (x : ℝ²) :
    curvRadius2 (cmcCylinderPatch cH) x = -(2 * cH)⁻¹ := by
  rw [curvRadius2_def, metricA2_cmcCylinderPatch hcH, coeffK0_cmcCylinderPatch hcH]
  have hne : 2 * cH ≠ 0 := mul_ne_zero two_ne_zero hcH
  field_simp [hne]

/-- Constant mean curvature $\mathcal{H}$ of `cmcCylinderPatch cH` everywhere on $\mathbb{R}^2$. -/
theorem meanCurvature_cmcCylinderPatch {cH : ℝ} (hcH : cH ≠ 0) (x : ℝ²) :
    ParametricSurface.meanCurvature (cmcCylinderPatch cH) x = cH := by
  rw [(isCurvatureLineOn_cmcCylinderPatch hcH).meanCurvature_eq_half_add (mem_univ x),
    principalCurv1_cmcCylinderPatch hcH, principalCurv2_cmcCylinderPatch hcH]; ring

/-- Vanishing Gaussian curvature $\mathcal{K} = 0$ of `cmcCylinderPatch cH`. -/
theorem gaussCurvature_cmcCylinderPatch {cH : ℝ} (hcH : cH ≠ 0) (x : ℝ²) :
    ParametricSurface.gaussCurvature (cmcCylinderPatch cH) x = 0 := by
  rw [(isCurvatureLineOn_cmcCylinderPatch hcH).gaussCurvature_eq_mul (mem_univ x),
    principalCurv1_cmcCylinderPatch hcH, zero_mul]

end CMCCylinderPatch

/-! ### 4. Beltrami pseudosphere (`pseudospherePatch`) -/

section PseudospherePatch

/-- Curvature-line parametrization of Beltrami's pseudosphere of radius `ρ > 0` in $\mathbb{R}^3$,
$r(\alpha, \beta) = (\rho\mathrm{sech}(\alpha/\rho)\cos(\beta/\rho),
-\rho\mathrm{sech}(\alpha/\rho)\sin(\beta/\rho), \alpha - \rho\tanh(\alpha/\rho))$. -/
def pseudospherePatch (ρ : ℝ) (x : ℝ²) : ℝ³ :=
  toLp 2 ![ρ * (Real.cosh (x 0 / ρ))⁻¹ * Real.cos (ρ⁻¹ * x 1),
    -(ρ * (Real.cosh (x 0 / ρ))⁻¹) * Real.sin (ρ⁻¹ * x 1),
    x 0 - ρ * Real.tanh (x 0 / ρ)]

/-- Definitional unfolding of `pseudospherePatch`. -/
theorem pseudospherePatch_def (ρ : ℝ) :
    pseudospherePatch ρ = fun x : ℝ² ↦
      toLp 2 ![ρ * (Real.cosh (x 0 / ρ))⁻¹ * Real.cos (ρ⁻¹ * x 1),
        -(ρ * (Real.cosh (x 0 / ρ))⁻¹) * Real.sin (ρ⁻¹ * x 1),
        x 0 - ρ * Real.tanh (x 0 / ρ)] := by rfl

/-- Pointwise evaluation of `pseudospherePatch`. -/
@[simp] theorem pseudospherePatch_apply (ρ : ℝ) (x : ℝ²) :
    pseudospherePatch ρ x =
      toLp 2 ![ρ * (Real.cosh (x 0 / ρ))⁻¹ * Real.cos (ρ⁻¹ * x 1),
        -(ρ * (Real.cosh (x 0 / ρ))⁻¹) * Real.sin (ρ⁻¹ * x 1),
        x 0 - ρ * Real.tanh (x 0 / ρ)] := by rfl

private def psR (ρ t : ℝ) : ℝ := ρ * (Real.cosh (t / ρ))⁻¹
private def psZ (ρ t : ℝ) : ℝ := t - ρ * Real.tanh (t / ρ)

private lemma contDiff_psR (ρ : ℝ) : ContDiff ℝ ⊤ (psR ρ) :=
  contDiff_const.mul ((Real.contDiff_cosh.comp (contDiff_id.div_const ρ)).inv fun t ↦
    (Real.cosh_pos (t / ρ)).ne')

private lemma contDiff_psZ (ρ : ℝ) : ContDiff ℝ ⊤ (psZ ρ) := by
  have ht : ContDiff ℝ ⊤ Real.tanh := by
    have hfun : Real.tanh = fun s ↦ Real.sinh s / Real.cosh s := funext Real.tanh_eq_sinh_div_cosh
    rw [hfun]; exact Real.contDiff_sinh.div Real.contDiff_cosh fun s ↦ (Real.cosh_pos s).ne'
  exact contDiff_id.sub (contDiff_const.mul (ht.comp (contDiff_id.div_const ρ)))

private lemma hasDerivAt_div_rho (ρ t : ℝ) : HasDerivAt (fun s : ℝ ↦ s / ρ) ρ⁻¹ t := by
  simpa only [one_div] using (hasDerivAt_id' t).div_const ρ

private lemma hasDerivAt_psR {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    HasDerivAt (psR ρ) (-(Real.cosh (t / ρ))⁻¹ * Real.tanh (t / ρ)) t := by
  refine (((hasDerivAt_inv_cosh (t / ρ)).comp t (hasDerivAt_div_rho ρ t)).const_mul ρ).congr_deriv
    ?_
  rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hρ.ne', (Real.cosh_pos (t / ρ)).ne']

private lemma hasDerivAt_psZ {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    HasDerivAt (psZ ρ) (Real.tanh (t / ρ) ^ 2) t := by
  refine ((hasDerivAt_id' t).sub
    (((hasDerivAt_tanh (t / ρ)).comp t (hasDerivAt_div_rho ρ t)).const_mul ρ)).congr_deriv ?_
  have hc := Real.cosh_sq_sub_sinh_sq (t / ρ)
  rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hρ.ne', (Real.cosh_pos (t / ρ)).ne']; linarith

private lemma tanh_div_pos {ρ : ℝ} (hρ : 0 < ρ) {x : ℝ²} (hx : x ∈ pseudosphereDomain) :
    0 < Real.tanh (x 0 / ρ) := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr (div_pos (mem_pseudosphereDomain_iff.mp hx) hρ))
    (Real.cosh_pos _)

private lemma sinh_div_ne_zero {ρ : ℝ} (hρ : 0 < ρ) {x : ℝ²} (hx : x ∈ pseudosphereDomain) :
    Real.sinh (x 0 / ρ) ≠ 0 :=
  (Real.sinh_pos_iff.mpr (div_pos (mem_pseudosphereDomain_iff.mp hx) hρ)).ne'

private lemma psR_mul_inv {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    psR ρ t * ρ⁻¹ = (Real.cosh (t / ρ))⁻¹ := by
  rw [psR]; field_simp [hρ.ne']

private def pseudosphereRevData {ρ : ℝ} (hρ : 0 < ρ) : RevData where
  R := psR ρ; Z := psZ ρ
  R' := fun t ↦ -(Real.cosh (t / ρ))⁻¹ * Real.tanh (t / ρ)
  Z' := fun t ↦ Real.tanh (t / ρ) ^ 2; a₁ := fun t ↦ Real.tanh (t / ρ)
  freq := ρ⁻¹; σ := -1; U := pseudosphereDomain; hU := isOpen_pseudosphereDomain
  hR := contDiff_psR ρ; hZ := contDiff_psZ ρ
  hR' := hasDerivAt_psR hρ; hZ' := hasDerivAt_psZ hρ; hσ := by norm_num
  ha₁ := fun _ hx ↦ tanh_div_pos hρ hx
  ha₂ := fun x _ ↦ by rw [psR_mul_inv hρ]; exact inv_pos.mpr (Real.cosh_pos _)
  hsq := fun x _ ↦ by
    linear_combination Real.tanh (x 0 / ρ) ^ 2 * tanh_sq_add_inv_cosh_sq (x 0 / ρ)

private lemma pseudospherePatch_eq_rev {ρ : ℝ} (hρ : 0 < ρ) :
    pseudospherePatch ρ = (pseudosphereRevData hρ).surf := by
  funext x; simp [pseudospherePatch, RevData.surf, pseudosphereRevData, psR, psZ]

/-- Global real-analytic smoothness (`ContDiff ℝ ⊤`) of `pseudospherePatch ρ`. -/
theorem contDiff_pseudospherePatch (ρ : ℝ) : ContDiff ℝ ⊤ (pseudospherePatch ρ) :=
  contDiff_toLp_three
    (((contDiff_psR ρ).comp contDiff_coord0).mul
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_coord1)))
    (((contDiff_psR ρ).comp contDiff_coord0).neg.mul
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_coord1)))
    ((contDiff_psZ ρ).comp contDiff_coord0)

/-- For every `ρ > 0`, `pseudospherePatch ρ` is a curvature-line surface on `pseudosphereDomain`.
-/
theorem isCurvatureLineOn_pseudospherePatch {ρ : ℝ} (hρ : 0 < ρ) :
    IsCurvatureLineOn (pseudospherePatch ρ) pseudosphereDomain := by
  rw [pseudospherePatch_eq_rev hρ]; exact (pseudosphereRevData hρ).isCurvatureLineOn

/-- First metric coefficient $A_1 = \tanh(\alpha/\rho)$ of `pseudospherePatch ρ` on
`pseudosphereDomain`. -/
theorem metricA1_pseudospherePatch {ρ : ℝ} (hρ : 0 < ρ) {x : ℝ²} (hx : x ∈ pseudosphereDomain) :
    metricA1 (pseudospherePatch ρ) x = Real.tanh (x 0 / ρ) := by
  rw [pseudospherePatch_eq_rev hρ]; exact (pseudosphereRevData hρ).metricA1_eq hx

/-- Second metric coefficient $A_2 = (\cosh(\alpha/\rho))^{-1}$ of `pseudospherePatch ρ`. -/
theorem metricA2_pseudospherePatch {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ²) :
    metricA2 (pseudospherePatch ρ) x = (Real.cosh (x 0 / ρ))⁻¹ := by
  rw [pseudospherePatch_eq_rev hρ]
  have h2 := psR_mul_inv hρ (x 0)
  rw [(pseudosphereRevData hρ).metricA2_at (by dsimp [pseudosphereRevData]; rw [h2]; positivity)]
  exact h2

/-- Curvature-line metric relation $A_1 = \cos(u_\rho)$ for `pseudospherePatch ρ`. -/
theorem metricA1_pseudospherePatch_eq_cos {ρ : ℝ} (hρ : 0 < ρ) {x : ℝ²}
    (hx : x ∈ pseudosphereDomain) :
    metricA1 (pseudospherePatch ρ) x = Real.cos (pseudosphereAngle ρ x) := by
  rw [metricA1_pseudospherePatch hρ hx, cos_pseudosphereAngle]

/-- Curvature-line metric relation $A_2 = \sin(u_\rho)$ for `pseudospherePatch ρ`. -/
theorem metricA2_pseudospherePatch_eq_sin {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ²) :
    metricA2 (pseudospherePatch ρ) x = Real.sin (pseudosphereAngle ρ x) := by
  rw [metricA2_pseudospherePatch hρ x, sin_pseudosphereAngle]

/-- First unit tangent vector $\mathbf{e}_1$ of `pseudospherePatch ρ`. -/
theorem unitTan1_pseudospherePatch {ρ : ℝ} (hρ : 0 < ρ) {x : ℝ²} (hx : x ∈ pseudosphereDomain) :
    unitTan1 (pseudospherePatch ρ) x =
      toLp 2 ![-(Real.cosh (x 0 / ρ))⁻¹ * Real.cos (ρ⁻¹ * x 1),
        (Real.cosh (x 0 / ρ))⁻¹ * Real.sin (ρ⁻¹ * x 1), Real.tanh (x 0 / ρ)] := by
  rw [pseudospherePatch_eq_rev hρ, (pseudosphereRevData hρ).unitTan1_eq hx]
  have ht : Real.tanh (x 0 / ρ) ≠ 0 := (tanh_div_pos hρ hx).ne'
  dsimp only [pseudosphereRevData]
  ext k; fin_cases k <;> dsimp <;> field_simp [ht]

/-- Second unit tangent vector $\mathbf{e}_2$ of `pseudospherePatch ρ`. -/
theorem unitTan2_pseudospherePatch {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ²) :
    unitTan2 (pseudospherePatch ρ) x =
      toLp 2 ![-Real.sin (ρ⁻¹ * x 1), -Real.cos (ρ⁻¹ * x 1), 0] := by
  rw [pseudospherePatch_eq_rev hρ]
  have h2 := psR_mul_inv hρ (x 0)
  simpa [pseudosphereRevData] using
    (pseudosphereRevData hρ).unitTan2_at (x := x)
      (by dsimp [pseudosphereRevData]; rw [h2]; positivity)

/-- Unit normal vector $\mathbf{N}$ of `pseudospherePatch ρ` on `pseudosphereDomain`. -/
theorem unitNormal_pseudospherePatch {ρ : ℝ} (hρ : 0 < ρ) {x : ℝ²}
    (hx : x ∈ pseudosphereDomain) :
    ParametricSurface.unitNormal (pseudospherePatch ρ) x =
      toLp 2 ![Real.tanh (x 0 / ρ) * Real.cos (ρ⁻¹ * x 1),
        -Real.tanh (x 0 / ρ) * Real.sin (ρ⁻¹ * x 1), (Real.cosh (x 0 / ρ))⁻¹] := by
  rw [pseudospherePatch_eq_rev hρ, (pseudosphereRevData hρ).unitNormal_eq hx]
  have ht : Real.tanh (x 0 / ρ) ≠ 0 := (tanh_div_pos hρ hx).ne'
  dsimp only [pseudosphereRevData]
  ext k; fin_cases k <;> dsimp <;> field_simp [ht]

/-- Connection coefficient $p = 0$ of `pseudospherePatch ρ` on `pseudosphereDomain`. -/
theorem coeffP_pseudospherePatch {ρ : ℝ} (hρ : 0 < ρ) {x : ℝ²} (hx : x ∈ pseudosphereDomain) :
    coeffP (pseudospherePatch ρ) x = 0 := by
  rw [pseudospherePatch_eq_rev hρ]; exact (pseudosphereRevData hρ).coeffP_eq hx

/-- Connection coefficient $q = -\rho^{-1}(\cosh(\alpha/\rho))^{-1}$ of `pseudospherePatch ρ`
on `pseudosphereDomain`. -/
theorem coeffQ_pseudospherePatch {ρ : ℝ} (hρ : 0 < ρ) {x : ℝ²} (hx : x ∈ pseudosphereDomain) :
    coeffQ (pseudospherePatch ρ) x = -(1 / ρ) * (Real.cosh (x 0 / ρ))⁻¹ := by
  rw [pseudospherePatch_eq_rev hρ, (pseudosphereRevData hρ).coeffQ_eq hx]
  have ht : Real.tanh (x 0 / ρ) ≠ 0 := (tanh_div_pos hρ hx).ne'
  dsimp only [pseudosphereRevData]; field_simp [hρ.ne', ht]

/-- First Weingarten coefficient $H_\circ = -\rho^{-1}(\cosh(\alpha/\rho))^{-1}$ of
`pseudospherePatch ρ` on `pseudosphereDomain`. -/
theorem coeffH0_pseudospherePatch {ρ : ℝ} (hρ : 0 < ρ) {x : ℝ²} (hx : x ∈ pseudosphereDomain) :
    coeffH0 (pseudospherePatch ρ) x = -(1 / ρ) * (Real.cosh (x 0 / ρ))⁻¹ := by
  rw [pseudospherePatch_eq_rev hρ]
  have hu' : HasDerivAt (fun t : ℝ ↦ -(Real.cosh (t / ρ))⁻¹)
      (ρ⁻¹ * (Real.sinh (x 0 / ρ) / Real.cosh (x 0 / ρ) ^ 2)) (x 0) := by
    have h := ((hasDerivAt_inv_cosh (x 0 / ρ)).comp (x 0) (hasDerivAt_div_rho ρ (x 0))).neg
    exact h.congr_deriv (by ring)
  have hv' : HasDerivAt (fun t : ℝ ↦ Real.tanh (t / ρ))
      (ρ⁻¹ * (1 / Real.cosh (x 0 / ρ) ^ 2)) (x 0) := by
    have h := (hasDerivAt_tanh (x 0 / ρ)).comp (x 0) (hasDerivAt_div_rho ρ (x 0))
    exact h.congr_deriv (by ring)
  rw [(pseudosphereRevData hρ).coeffH0_eq (u := fun t ↦ -(Real.cosh (t / ρ))⁻¹)
    (v := fun t ↦ Real.tanh (t / ρ))
    (fun y hy ↦ by
      have ht : Real.tanh (y 0 / ρ) ≠ 0 := (tanh_div_pos hρ hy).ne'
      dsimp only [pseudosphereRevData]; field_simp [ht])
    (fun y hy ↦ by
      have ht : Real.tanh (y 0 / ρ) ≠ 0 := (tanh_div_pos hρ hy).ne'
      dsimp only [pseudosphereRevData]; field_simp [ht])
    hx hu' hv', Real.tanh_eq_sinh_div_cosh]
  have hc := Real.cosh_sq_sub_sinh_sq (x 0 / ρ)
  dsimp only [pseudosphereRevData]; field_simp [hρ.ne', (Real.cosh_pos (x 0 / ρ)).ne']; linarith

/-- Second Weingarten coefficient $K_\circ = \rho^{-1}\tanh(\alpha/\rho)$ of
`pseudospherePatch ρ` on `pseudosphereDomain`. -/
theorem coeffK0_pseudospherePatch {ρ : ℝ} (hρ : 0 < ρ) {x : ℝ²} (hx : x ∈ pseudosphereDomain) :
    coeffK0 (pseudospherePatch ρ) x = (1 / ρ) * Real.tanh (x 0 / ρ) := by
  rw [pseudospherePatch_eq_rev hρ, (pseudosphereRevData hρ).coeffK0_eq hx]
  have ht : Real.tanh (x 0 / ρ) ≠ 0 := (tanh_div_pos hρ hx).ne'
  dsimp only [pseudosphereRevData]; field_simp [hρ.ne', ht]

/-- Weingarten relation $H_\circ = -\rho^{-1}\sin(u_\rho)$ for `pseudospherePatch ρ`. -/
theorem coeffH0_pseudospherePatch_eq_sin {ρ : ℝ} (hρ : 0 < ρ) {x : ℝ²}
    (hx : x ∈ pseudosphereDomain) :
    coeffH0 (pseudospherePatch ρ) x = -(1 / ρ) * Real.sin (pseudosphereAngle ρ x) := by
  rw [coeffH0_pseudospherePatch hρ hx, sin_pseudosphereAngle]

/-- Weingarten relation $K_\circ = \rho^{-1}\cos(u_\rho)$ for `pseudospherePatch ρ`. -/
theorem coeffK0_pseudospherePatch_eq_cos {ρ : ℝ} (hρ : 0 < ρ) {x : ℝ²}
    (hx : x ∈ pseudosphereDomain) :
    coeffK0 (pseudospherePatch ρ) x = (1 / ρ) * Real.cos (pseudosphereAngle ρ x) := by
  rw [coeffK0_pseudospherePatch hρ hx, cos_pseudosphereAngle]

/-- First principal curvature $\kappa_1 = (\rho\sinh(\alpha/\rho))^{-1}$ of `pseudospherePatch ρ`
on `pseudosphereDomain`. -/
theorem principalCurv1_pseudospherePatch {ρ : ℝ} (hρ : 0 < ρ) {x : ℝ²}
    (hx : x ∈ pseudosphereDomain) :
    principalCurv1 (pseudospherePatch ρ) x = (ρ * Real.sinh (x 0 / ρ))⁻¹ := by
  rw [principalCurv1_def, coeffH0_pseudospherePatch hρ hx, metricA1_pseudospherePatch hρ hx,
    Real.tanh_eq_sinh_div_cosh]
  field_simp [hρ.ne', sinh_div_ne_zero hρ hx, (Real.cosh_pos (x 0 / ρ)).ne']

/-- Second principal curvature $\kappa_2 = -\sinh(\alpha/\rho) / \rho$ of `pseudospherePatch ρ`
on `pseudosphereDomain`. -/
theorem principalCurv2_pseudospherePatch {ρ : ℝ} (hρ : 0 < ρ) {x : ℝ²}
    (hx : x ∈ pseudosphereDomain) :
    principalCurv2 (pseudospherePatch ρ) x = -Real.sinh (x 0 / ρ) / ρ := by
  rw [principalCurv2_def, coeffK0_pseudospherePatch hρ hx, metricA2_pseudospherePatch hρ x,
    Real.tanh_eq_sinh_div_cosh]
  field_simp [hρ.ne', (Real.cosh_pos (x 0 / ρ)).ne']

/-- First principal curvature radius $R_1 = -\rho\sinh(\alpha/\rho)$ of `pseudospherePatch ρ`
on `pseudosphereDomain`. -/
theorem curvRadius1_pseudospherePatch {ρ : ℝ} (hρ : 0 < ρ) {x : ℝ²}
    (hx : x ∈ pseudosphereDomain) :
    curvRadius1 (pseudospherePatch ρ) x = -ρ * Real.sinh (x 0 / ρ) := by
  rw [curvRadius1_def, metricA1_pseudospherePatch hρ hx, coeffH0_pseudospherePatch hρ hx,
    Real.tanh_eq_sinh_div_cosh]
  field_simp [hρ.ne', (Real.cosh_pos (x 0 / ρ)).ne']

/-- Second principal curvature radius $R_2 = \rho / \sinh(\alpha/\rho)$ of `pseudospherePatch ρ`
on `pseudosphereDomain`. -/
theorem curvRadius2_pseudospherePatch {ρ : ℝ} (hρ : 0 < ρ) {x : ℝ²}
    (hx : x ∈ pseudosphereDomain) :
    curvRadius2 (pseudospherePatch ρ) x = ρ / Real.sinh (x 0 / ρ) := by
  rw [curvRadius2_def, metricA2_pseudospherePatch hρ x, coeffK0_pseudospherePatch hρ hx,
    Real.tanh_eq_sinh_div_cosh]
  field_simp [hρ.ne', sinh_div_ne_zero hρ hx, (Real.cosh_pos (x 0 / ρ)).ne']

/-- Mean curvature of `pseudospherePatch ρ` on `pseudosphereDomain`. -/
theorem meanCurvature_pseudospherePatch {ρ : ℝ} (hρ : 0 < ρ) {x : ℝ²}
    (hx : x ∈ pseudosphereDomain) :
    ParametricSurface.meanCurvature (pseudospherePatch ρ) x =
      ((Real.sinh (x 0 / ρ))⁻¹ - Real.sinh (x 0 / ρ)) / (2 * ρ) := by
  rw [(isCurvatureLineOn_pseudospherePatch hρ).meanCurvature_eq_half_add hx,
    principalCurv1_pseudospherePatch hρ hx, principalCurv2_pseudospherePatch hρ hx]
  field_simp [hρ.ne', sinh_div_ne_zero hρ hx]; ring

/-- Constant negative Gaussian curvature $\mathcal{K} = -1 / \rho^2$ of `pseudospherePatch ρ`
everywhere on `pseudosphereDomain`. -/
theorem gaussCurvature_pseudospherePatch {ρ : ℝ} (hρ : 0 < ρ) {x : ℝ²}
    (hx : x ∈ pseudosphereDomain) :
    ParametricSurface.gaussCurvature (pseudospherePatch ρ) x = -1 / ρ ^ 2 := by
  rw [(isCurvatureLineOn_pseudospherePatch hρ).gaussCurvature_eq_mul hx,
    principalCurv1_pseudospherePatch hρ hx, principalCurv2_pseudospherePatch hρ hx]
  field_simp [hρ.ne', sinh_div_ne_zero hρ hx]

end PseudospherePatch

end Papers.arxiv_2406_05997
