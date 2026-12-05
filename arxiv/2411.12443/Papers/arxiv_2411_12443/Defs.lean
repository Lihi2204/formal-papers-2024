module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Yu, Tailong Jin, Yanfeng Shen, Lei
   Zhang, "Local interaction simulation approach for the acoustic wave equation with perfectly
   matched layer", arXiv:2411.12443, https://arxiv.org/abs/2411.12443. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Core 2D Carriers, Differential Operators, and Medium Profiles (`arXiv:2411.12443`)

Canonical two-dimensional Euclidean carriers, spatial partial derivatives, divergence and Laplacian
identities, four-quadrant heterogeneous medium parameters for the Local Interaction Simulation
Approach (LISA), perfectly matched layer (PML) polynomial damping profiles, and exact
manufactured/source profiles from Sections 1–4 of Tao Yu, Tailong Jin, Yanfeng Shen, and Lei Zhang,
*Local interaction simulation approach for the acoustic wave equation with perfectly matched layer*
(`main.tex`, `arXiv:2411.12443`).

## Main declarations

* **2D Euclidean carrier and spatial differential operators**:
  * `Papers.arxiv_2411_12443.Space2D`, `Papers.arxiv_2411_12443.pt2D`,
    `Papers.arxiv_2411_12443.eX`, `Papers.arxiv_2411_12443.eY`.
  * `Papers.arxiv_2411_12443.partialX`, `Papers.arxiv_2411_12443.partialY`,
    `Papers.arxiv_2411_12443.secondPartialX`,
    `Papers.arxiv_2411_12443.secondPartialY`,
    `Papers.arxiv_2411_12443.divergence2D`,
    `Papers.arxiv_2411_12443.partialX_eq_gradient`,
    `Papers.arxiv_2411_12443.partialY_eq_gradient`,
    `Papers.arxiv_2411_12443.divergence2D_eq_add_partial`,
    `Papers.arxiv_2411_12443.laplacian_eq_secondPartialX_add_secondPartialY`.
  * Complex-valued spatial operators: `Papers.arxiv_2411_12443.partialXC`,
    `Papers.arxiv_2411_12443.partialYC`, `Papers.arxiv_2411_12443.secondPartialXC`,
    `Papers.arxiv_2411_12443.secondPartialYC`,
    `Papers.arxiv_2411_12443.divergence2DC`,
    `Papers.arxiv_2411_12443.laplacianC`.
* **Four-quadrant LISA medium parameters**:
  * `Papers.arxiv_2411_12443.QuadMedium`,
    `Papers.arxiv_2411_12443.QuadMedium.IsPositive`,
    `Papers.arxiv_2411_12443.QuadMedium.waveSpeedSq`,
    `Papers.arxiv_2411_12443.QuadMedium.lisaAlpha`,
    `Papers.arxiv_2411_12443.QuadMedium.lisaBeta`,
    `Papers.arxiv_2411_12443.QuadMedium.lisaRho5`,
    `Papers.arxiv_2411_12443.QuadMedium.lisaRho6`,
    `Papers.arxiv_2411_12443.QuadMedium.lisaRho7`,
    `Papers.arxiv_2411_12443.QuadMedium.lisaRho8`.
  * Concrete instances: `Papers.arxiv_2411_12443.QuadMedium.homog`,
    `Papers.arxiv_2411_12443.QuadMedium.multilayer`,
    `Papers.arxiv_2411_12443.ex3InterfaceMedium`,
    `Papers.arxiv_2411_12443.fourDistinctMedium`.
* **PML damping profiles and Section 4 fields**:
  * `Papers.arxiv_2411_12443.PMLDamping`,
    `Papers.arxiv_2411_12443.pmlLambdaMax`,
    `Papers.arxiv_2411_12443.pmlDampingPoly`,
    `Papers.arxiv_2411_12443.exactWaveSol`,
    `Papers.arxiv_2411_12443.nonConstBulkModulus`,
    `Papers.arxiv_2411_12443.ex2Source`,
    `Papers.arxiv_2411_12443.gaussianCosSource`.

## Source correspondence

* `main.tex` (`arXiv:2411.12443`):
  * Section 1 (eq. (1)): `Space2D`,
    `laplacian_eq_secondPartialX_add_secondPartialY`.
  * Section 2 (cross-point medium parameters and LISA harmonic averages, eqs. (22)–(27)):
    `QuadMedium`, `QuadMedium.lisaAlpha`, `QuadMedium.lisaBeta`, `QuadMedium.lisaRho5`,
    `QuadMedium.lisaRho6`, `QuadMedium.lisaRho7`, `QuadMedium.lisaRho8`, `QuadMedium.homog`,
    `QuadMedium.multilayer`.
  * Section 3 (PML damping functions, eq. (33) and eqs. (65)–(66)): `PMLDamping`,
    `pmlLambdaMax`, `pmlDampingPoly`.
  * Section 4 (Examples 1–5, eq. (67) and eq. (72)):
    `exactWaveSol`, `nonConstBulkModulus`, `ex2Source`, `ex3InterfaceMedium`,
    `gaussianCosSource`.
-/

@[expose] public section

namespace Papers.arxiv_2411_12443

open InnerProductSpace
open scoped Laplacian

noncomputable section

/-! ### 1. 2D Euclidean Carrier and Spatial Differential Operators -/

section SpatialOperators

/-- Two-dimensional spatial domain `EuclideanSpace ℝ (Fin 2)`. -/
abbrev Space2D : Type := EuclideanSpace ℝ (Fin 2)

/-- Constructs a point `(x, y)` in `Space2D`. -/
def pt2D (x y : ℝ) : Space2D := WithLp.toLp 2 ![x, y]

/-- Definitional unfolding of `pt2D`. -/
theorem pt2D_def (x y : ℝ) : pt2D x y = WithLp.toLp 2 ![x, y] := rfl

/-- First coordinate of `pt2D x y`. -/
@[simp, grind =]
theorem pt2D_zero (x y : ℝ) : pt2D x y 0 = x := rfl

/-- Second coordinate of `pt2D x y`. -/
@[simp, grind =]
theorem pt2D_one (x y : ℝ) : pt2D x y 1 = y := rfl

/-- Reconstruction of any point `p : Space2D` from its two coordinates. -/
@[simp, grind =]
theorem pt2D_eta (p : Space2D) : pt2D (p 0) (p 1) = p := by
  ext i
  fin_cases i <;> rfl

/-- Standard unit vector in the `x`-direction on `Space2D`. -/
def eX : Space2D := EuclideanSpace.single 0 1

/-- Standard unit vector in the `y`-direction on `Space2D`. -/
def eY : Space2D := EuclideanSpace.single 1 1

/-- Definitional unfolding of `eX`. -/
theorem eX_def : eX = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := rfl

/-- Definitional unfolding of `eY`. -/
theorem eY_def : eY = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := rfl

/-- First coordinate of `eX`. -/
@[simp, grind =]
theorem eX_zero : eX 0 = 1 := by simp [eX]

/-- Second coordinate of `eX`. -/
@[simp, grind =]
theorem eX_one : eX 1 = 0 := by simp [eX]

/-- First coordinate of `eY`. -/
@[simp, grind =]
theorem eY_zero : eY 0 = 0 := by simp [eY]

/-- Second coordinate of `eY`. -/
@[simp, grind =]
theorem eY_one : eY 1 = 1 := by simp [eY]

/-- Norm of `eX` is `1`. -/
@[simp, grind =]
theorem norm_eX : ‖eX‖ = 1 := by simp [eX]

/-- Norm of `eY` is `1`. -/
@[simp, grind =]
theorem norm_eY : ‖eY‖ = 1 := by simp [eY]

/-- `eX` equals `EuclideanSpace.basisFun (Fin 2) ℝ 0`. -/
theorem eX_eq_basisFun : eX = EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
  simp [eX]

/-- `eY` equals `EuclideanSpace.basisFun (Fin 2) ℝ 1`. -/
theorem eY_eq_basisFun : eY = EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
  simp [eY]

/-- First-order partial derivative `∂f/∂x` of `f : Space2D → ℝ` at `p`. -/
def partialX (f : Space2D → ℝ) (p : Space2D) : ℝ := fderiv ℝ f p eX

/-- First-order partial derivative `∂f/∂y` of `f : Space2D → ℝ` at `p`. -/
def partialY (f : Space2D → ℝ) (p : Space2D) : ℝ := fderiv ℝ f p eY

/-- Second-order pure partial derivative `∂²f/∂x²` of `f : Space2D → ℝ` at `p`. -/
def secondPartialX (f : Space2D → ℝ) (p : Space2D) : ℝ := fderiv ℝ (partialX f) p eX

/-- Second-order pure partial derivative `∂²f/∂y²` of `f : Space2D → ℝ` at `p`. -/
def secondPartialY (f : Space2D → ℝ) (p : Space2D) : ℝ := fderiv ℝ (partialY f) p eY

/-- Two-dimensional spatial divergence `∇ · v = ∂v_x/∂x + ∂v_y/∂y` for `v : Space2D → Space2D`. -/
def divergence2D (v : Space2D → Space2D) (p : Space2D) : ℝ :=
  fderiv ℝ v p eX 0 + fderiv ℝ v p eY 1

/-- Definitional unfolding of `partialX`. -/
theorem partialX_def (f : Space2D → ℝ) (p : Space2D) :
    partialX f p = fderiv ℝ f p eX := rfl

/-- Definitional unfolding of `partialY`. -/
theorem partialY_def (f : Space2D → ℝ) (p : Space2D) :
    partialY f p = fderiv ℝ f p eY := rfl

/-- Definitional unfolding of `secondPartialX`. -/
theorem secondPartialX_def (f : Space2D → ℝ) (p : Space2D) :
    secondPartialX f p = fderiv ℝ (partialX f) p eX := rfl

/-- Definitional unfolding of `secondPartialY`. -/
theorem secondPartialY_def (f : Space2D → ℝ) (p : Space2D) :
    secondPartialY f p = fderiv ℝ (partialY f) p eY := rfl

/-- Definitional unfolding of `divergence2D`. -/
theorem divergence2D_def (v : Space2D → Space2D) (p : Space2D) :
    divergence2D v p = fderiv ℝ v p eX 0 + fderiv ℝ v p eY 1 := rfl

/-- `partialX` vanishes on constant scalar fields. -/
@[simp]
theorem partialX_const (c : ℝ) (p : Space2D) : partialX (fun _ ↦ c) p = 0 := by
  simp [partialX]

/-- `partialY` vanishes on constant scalar fields. -/
@[simp]
theorem partialY_const (c : ℝ) (p : Space2D) : partialY (fun _ ↦ c) p = 0 := by
  simp [partialY]

/-- `secondPartialX` vanishes on constant scalar fields. -/
@[simp]
theorem secondPartialX_const (c : ℝ) (p : Space2D) : secondPartialX (fun _ ↦ c) p = 0 := by
  have h : partialX (fun _ ↦ c) = fun _ ↦ (0 : ℝ) := funext (partialX_const c)
  rw [secondPartialX_def, h]
  simp

/-- `secondPartialY` vanishes on constant scalar fields. -/
@[simp]
theorem secondPartialY_const (c : ℝ) (p : Space2D) : secondPartialY (fun _ ↦ c) p = 0 := by
  have h : partialY (fun _ ↦ c) = fun _ ↦ (0 : ℝ) := funext (partialY_const c)
  rw [secondPartialY_def, h]
  simp

/-- `divergence2D` vanishes on constant vector fields. -/
@[simp]
theorem divergence2D_const (c : Space2D) (p : Space2D) : divergence2D (fun _ ↦ c) p = 0 := by
  simp [divergence2D]

/-- `partialX` equals the first coordinate of Mathlib's `gradient`. -/
theorem partialX_eq_gradient (f : Space2D → ℝ) (p : Space2D) :
    partialX f p = gradient f p 0 := by
  rw [partialX_def, ← inner_gradient_left, eX, EuclideanSpace.inner_single_right, one_mul,
    starRingEnd_apply, star_trivial]

/-- `partialY` equals the second coordinate of Mathlib's `gradient`. -/
theorem partialY_eq_gradient (f : Space2D → ℝ) (p : Space2D) :
    partialY f p = gradient f p 1 := by
  rw [partialY_def, ← inner_gradient_left, eY, EuclideanSpace.inner_single_right, one_mul,
    starRingEnd_apply, star_trivial]

private def coordProj (i : Fin 2) : Space2D →L[ℝ] ℝ :=
  EuclideanSpace.proj i

/-- Componentwise expression for `divergence2D` at a point of differentiability. -/
theorem divergence2D_eq_add_partial {v : Space2D → Space2D} {p : Space2D}
    (hv : DifferentiableAt ℝ v p) :
    divergence2D v p =
      partialX (fun q ↦ v q 0) p + partialY (fun q ↦ v q 1) p := by
  have hx : fderiv ℝ (fun q ↦ v q 0) p = (coordProj 0).comp (fderiv ℝ v p) :=
    ((coordProj 0).hasFDerivAt.comp p hv.hasFDerivAt).fderiv
  have hy : fderiv ℝ (fun q ↦ v q 1) p = (coordProj 1).comp (fderiv ℝ v p) :=
    ((coordProj 1).hasFDerivAt.comp p hv.hasFDerivAt).fderiv
  rw [divergence2D_def, partialX_def, partialY_def, hx, hy]
  rfl

/-- Additivity of `partialX` at a point where both functions are differentiable. -/
theorem partialX_add {f g : Space2D → ℝ} {p : Space2D}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialX (fun q ↦ f q + g q) p = partialX f p + partialX g p := by
  change fderiv ℝ (f + g) p eX = fderiv ℝ f p eX + fderiv ℝ g p eX
  rw [fderiv_add hf hg, add_apply]

/-- Additivity of `partialY` at a point where both functions are differentiable. -/
theorem partialY_add {f g : Space2D → ℝ} {p : Space2D}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialY (fun q ↦ f q + g q) p = partialY f p + partialY g p := by
  change fderiv ℝ (f + g) p eY = fderiv ℝ f p eY + fderiv ℝ g p eY
  rw [fderiv_add hf hg, add_apply]

/-- Scalar homogeneity of `partialX`. -/
theorem partialX_const_mul (c : ℝ) (f : Space2D → ℝ) (p : Space2D) :
    partialX (fun q ↦ c * f q) p = c * partialX f p := by
  change fderiv ℝ (c • f) p eX = c * fderiv ℝ f p eX
  rw [fderiv_const_smul_field, Pi.smul_apply, smul_apply, smul_eq_mul]

/-- Scalar homogeneity of `partialY`. -/
theorem partialY_const_mul (c : ℝ) (f : Space2D → ℝ) (p : Space2D) :
    partialY (fun q ↦ c * f q) p = c * partialY f p := by
  change fderiv ℝ (c • f) p eY = c * fderiv ℝ f p eY
  rw [fderiv_const_smul_field, Pi.smul_apply, smul_apply, smul_eq_mul]

/-- Additivity of `divergence2D` at a point where both fields are differentiable. -/
theorem divergence2D_add {v w : Space2D → Space2D} {p : Space2D}
    (hv : DifferentiableAt ℝ v p) (hw : DifferentiableAt ℝ w p) :
    divergence2D (fun q ↦ v q + w q) p = divergence2D v p + divergence2D w p := by
  rw [divergence2D_def, divergence2D_def, divergence2D_def]
  change fderiv ℝ (v + w) p eX 0 + fderiv ℝ (v + w) p eY 1 = _
  rw [fderiv_add hv hw, add_apply, add_apply]
  simp only [PiLp.add_apply]
  ring

/-- Constant scalar scaling of `divergence2D`. -/
theorem divergence2D_const_smul (c : ℝ) (v : Space2D → Space2D) (p : Space2D) :
    divergence2D (fun q ↦ c • v q) p = c * divergence2D v p := by
  rw [divergence2D_def, divergence2D_def]
  change fderiv ℝ (c • v) p eX 0 + fderiv ℝ (c • v) p eY 1 = _
  rw [fderiv_const_smul_field, Pi.smul_apply, smul_apply, smul_apply]
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

private theorem secondPartialDir_eq_iteratedFDeriv {f : Space2D → ℝ} {p v : Space2D}
    (hf : ContDiffAt ℝ 2 f p) :
    fderiv ℝ (fun q ↦ fderiv ℝ f q v) p v = iteratedFDeriv ℝ 2 f p ![v, v] := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
  have happ : fderiv ℝ (fun q ↦ fderiv ℝ f q v) p =
      (ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) p) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp p hd.hasFDerivAt).fderiv
  rw [happ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    iteratedFDeriv_two_apply]
  rfl

/-- Bridge from Mathlib's coordinate-free Laplacian `Δ f p` to `∂²f/∂x² + ∂²f/∂y²` for any
function `f` that is `C²` at `p`. -/
theorem laplacian_eq_secondPartialX_add_secondPartialY {f : Space2D → ℝ} {p : Space2D}
    (hf : ContDiffAt ℝ 2 f p) :
    Δ f p = secondPartialX f p + secondPartialY f p := by
  have hL := congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin 2) ℝ)) p
  have hx : partialX f = fun q ↦ fderiv ℝ f q eX := rfl
  have hy : partialY f = fun q ↦ fderiv ℝ f q eY := rfl
  rw [hL, Fin.sum_univ_two, ← eX_eq_basisFun, ← eY_eq_basisFun,
    secondPartialX_def, secondPartialY_def, hx, hy,
    secondPartialDir_eq_iteratedFDeriv (v := eX) hf,
    secondPartialDir_eq_iteratedFDeriv (v := eY) hf]

/-- Complex-valued first partial derivative `∂f/∂x` on `Space2D`. -/
def partialXC (f : Space2D → ℂ) (p : Space2D) : ℂ := fderiv ℝ f p eX

/-- Complex-valued first partial derivative `∂f/∂y` on `Space2D`. -/
def partialYC (f : Space2D → ℂ) (p : Space2D) : ℂ := fderiv ℝ f p eY

/-- Complex-valued second partial derivative `∂²f/∂x²` on `Space2D`. -/
def secondPartialXC (f : Space2D → ℂ) (p : Space2D) : ℂ := fderiv ℝ (partialXC f) p eX

/-- Complex-valued second partial derivative `∂²f/∂y²` on `Space2D`. -/
def secondPartialYC (f : Space2D → ℂ) (p : Space2D) : ℂ := fderiv ℝ (partialYC f) p eY

/-- Complex-valued two-dimensional divergence `∂v_x/∂x + ∂v_y/∂y` on `Space2D`. -/
def divergence2DC (vx vy : Space2D → ℂ) (p : Space2D) : ℂ :=
  partialXC vx p + partialYC vy p

/-- Complex-valued two-dimensional Laplacian `∂²u/∂x² + ∂²u/∂y²` on `Space2D`. -/
def laplacianC (u : Space2D → ℂ) (p : Space2D) : ℂ :=
  secondPartialXC u p + secondPartialYC u p

/-- Definitional unfolding of `partialXC`. -/
theorem partialXC_def (f : Space2D → ℂ) (p : Space2D) :
    partialXC f p = fderiv ℝ f p eX := rfl

/-- Definitional unfolding of `partialYC`. -/
theorem partialYC_def (f : Space2D → ℂ) (p : Space2D) :
    partialYC f p = fderiv ℝ f p eY := rfl

/-- Definitional unfolding of `secondPartialXC`. -/
theorem secondPartialXC_def (f : Space2D → ℂ) (p : Space2D) :
    secondPartialXC f p = fderiv ℝ (partialXC f) p eX := rfl

/-- Definitional unfolding of `secondPartialYC`. -/
theorem secondPartialYC_def (f : Space2D → ℂ) (p : Space2D) :
    secondPartialYC f p = fderiv ℝ (partialYC f) p eY := rfl

/-- Definitional unfolding of `divergence2DC`. -/
theorem divergence2DC_def (vx vy : Space2D → ℂ) (p : Space2D) :
    divergence2DC vx vy p = partialXC vx p + partialYC vy p := rfl

/-- Definitional unfolding of `laplacianC`. -/
theorem laplacianC_def (u : Space2D → ℂ) (p : Space2D) :
    laplacianC u p = secondPartialXC u p + secondPartialYC u p := rfl

/-- Constant complex scalar scaling of `partialXC`. -/
theorem partialXC_const_mul (c : ℂ) (f : Space2D → ℂ) (p : Space2D) :
    partialXC (fun q ↦ c * f q) p = c * partialXC f p := by
  change fderiv ℝ (c • f) p eX = c * fderiv ℝ f p eX
  rw [fderiv_const_smul_field, Pi.smul_apply, smul_apply, smul_eq_mul]

/-- Constant complex scalar scaling of `partialYC`. -/
theorem partialYC_const_mul (c : ℂ) (f : Space2D → ℂ) (p : Space2D) :
    partialYC (fun q ↦ c * f q) p = c * partialYC f p := by
  change fderiv ℝ (c • f) p eY = c * fderiv ℝ f p eY
  rw [fderiv_const_smul_field, Pi.smul_apply, smul_apply, smul_eq_mul]

end SpatialOperators

/-! ### 2. Four-Quadrant LISA Medium Parameters and Concrete Instances -/

section QuadMedia

/-- Physical parameters `(ρ_k, μ_k)` (`k = 0,1,2,3` matching quadrants `1,2,3,4` around a LISA
cross point `P`: NE, NW, SW, SE) with density `ρ` and bulk modulus `μ`. -/
@[ext]
structure QuadMedium where
  /-- Cell densities `ρ₁, ρ₂, ρ₃, ρ₄`. -/
  ρ : Fin 4 → ℝ
  /-- Cell bulk moduli `μ₁, μ₂, μ₃, μ₄`. -/
  μ : Fin 4 → ℝ

/-- Positivity predicate for physical densities and bulk moduli in all four cells. -/
def QuadMedium.IsPositive (m : QuadMedium) : Prop :=
  (∀ k : Fin 4, 0 < m.ρ k) ∧ (∀ k : Fin 4, 0 < m.μ k)

/-- Definitional unfolding of `QuadMedium.IsPositive`. -/
theorem QuadMedium.isPositive_iff (m : QuadMedium) :
    m.IsPositive ↔ (∀ k : Fin 4, 0 < m.ρ k) ∧ (∀ k : Fin 4, 0 < m.μ k) := Iff.rfl

/-- Squared wave velocity `c_k² = μ_k / ρ_k` in quadrant `k`. -/
def QuadMedium.waveSpeedSq (m : QuadMedium) (k : Fin 4) : ℝ := m.μ k / m.ρ k

/-- Averaged reciprocal bulk modulus `α = (1/4) ∑_{k=1}^4 μ_k⁻¹`. -/
def QuadMedium.lisaAlpha (m : QuadMedium) : ℝ :=
  (1 / 4 : ℝ) * ∑ k : Fin 4, (m.μ k)⁻¹

/-- Harmonic cross-point density `β = (∑_{k=1}^4 ρ_k⁻¹)⁻¹`. -/
def QuadMedium.lisaBeta (m : QuadMedium) : ℝ :=
  (∑ k : Fin 4, (m.ρ k)⁻¹)⁻¹

/-- Interface harmonic density `ρ₅ = ((1/2)(ρ₁⁻¹ + ρ₄⁻¹))⁻¹` along `+x`. -/
def QuadMedium.lisaRho5 (m : QuadMedium) : ℝ :=
  ((1 / 2 : ℝ) * ((m.ρ 0)⁻¹ + (m.ρ 3)⁻¹))⁻¹

/-- Interface harmonic density `ρ₆ = ((1/2)(ρ₁⁻¹ + ρ₂⁻¹))⁻¹` along `+y`. -/
def QuadMedium.lisaRho6 (m : QuadMedium) : ℝ :=
  ((1 / 2 : ℝ) * ((m.ρ 0)⁻¹ + (m.ρ 1)⁻¹))⁻¹

/-- Interface harmonic density `ρ₇ = ((1/2)(ρ₂⁻¹ + ρ₃⁻¹))⁻¹` along `-x`. -/
def QuadMedium.lisaRho7 (m : QuadMedium) : ℝ :=
  ((1 / 2 : ℝ) * ((m.ρ 1)⁻¹ + (m.ρ 2)⁻¹))⁻¹

/-- Interface harmonic density `ρ₈ = ((1/2)(ρ₃⁻¹ + ρ₄⁻¹))⁻¹` along `-y`. -/
def QuadMedium.lisaRho8 (m : QuadMedium) : ℝ :=
  ((1 / 2 : ℝ) * ((m.ρ 2)⁻¹ + (m.ρ 3)⁻¹))⁻¹

/-- Definitional unfolding of `QuadMedium.waveSpeedSq`. -/
theorem QuadMedium.waveSpeedSq_def (m : QuadMedium) (k : Fin 4) :
    m.waveSpeedSq k = m.μ k / m.ρ k := rfl

/-- Definitional unfolding of `QuadMedium.lisaAlpha`. -/
theorem QuadMedium.lisaAlpha_def (m : QuadMedium) :
    m.lisaAlpha = (1 / 4 : ℝ) * ∑ k : Fin 4, (m.μ k)⁻¹ := rfl

/-- Definitional unfolding of `QuadMedium.lisaBeta`. -/
theorem QuadMedium.lisaBeta_def (m : QuadMedium) :
    m.lisaBeta = (∑ k : Fin 4, (m.ρ k)⁻¹)⁻¹ := rfl

/-- Definitional unfolding of `QuadMedium.lisaRho5`. -/
theorem QuadMedium.lisaRho5_def (m : QuadMedium) :
    m.lisaRho5 = ((1 / 2 : ℝ) * ((m.ρ 0)⁻¹ + (m.ρ 3)⁻¹))⁻¹ := rfl

/-- Definitional unfolding of `QuadMedium.lisaRho6`. -/
theorem QuadMedium.lisaRho6_def (m : QuadMedium) :
    m.lisaRho6 = ((1 / 2 : ℝ) * ((m.ρ 0)⁻¹ + (m.ρ 1)⁻¹))⁻¹ := rfl

/-- Definitional unfolding of `QuadMedium.lisaRho7`. -/
theorem QuadMedium.lisaRho7_def (m : QuadMedium) :
    m.lisaRho7 = ((1 / 2 : ℝ) * ((m.ρ 1)⁻¹ + (m.ρ 2)⁻¹))⁻¹ := rfl

/-- Definitional unfolding of `QuadMedium.lisaRho8`. -/
theorem QuadMedium.lisaRho8_def (m : QuadMedium) :
    m.lisaRho8 = ((1 / 2 : ℝ) * ((m.ρ 2)⁻¹ + (m.ρ 3)⁻¹))⁻¹ := rfl

/-- Positivity of `m.waveSpeedSq k` when `m.IsPositive`. -/
theorem QuadMedium.IsPositive.waveSpeedSq_pos {m : QuadMedium} (hm : m.IsPositive) (k : Fin 4) :
    0 < m.waveSpeedSq k :=
  div_pos (hm.2 k) (hm.1 k)

/-- Positivity of `m.lisaAlpha` when `m.IsPositive`. -/
theorem QuadMedium.IsPositive.lisaAlpha_pos {m : QuadMedium} (hm : m.IsPositive) :
    0 < m.lisaAlpha := by
  rw [QuadMedium.lisaAlpha_def]
  exact mul_pos (by norm_num) (Finset.sum_pos (fun k _ ↦ inv_pos.mpr (hm.2 k)) Finset.univ_nonempty)

/-- Positivity of `m.lisaBeta` when `m.IsPositive`. -/
theorem QuadMedium.IsPositive.lisaBeta_pos {m : QuadMedium} (hm : m.IsPositive) :
    0 < m.lisaBeta := by
  rw [QuadMedium.lisaBeta_def]
  exact inv_pos.mpr (Finset.sum_pos (fun k _ ↦ inv_pos.mpr (hm.1 k)) Finset.univ_nonempty)

/-- Positivity of `m.lisaRho5` when `m.IsPositive`. -/
theorem QuadMedium.IsPositive.lisaRho5_pos {m : QuadMedium} (hm : m.IsPositive) :
    0 < m.lisaRho5 := by
  rw [QuadMedium.lisaRho5_def]
  exact inv_pos.mpr (mul_pos (by norm_num) (add_pos (inv_pos.mpr (hm.1 0)) (inv_pos.mpr (hm.1 3))))

/-- Positivity of `m.lisaRho6` when `m.IsPositive`. -/
theorem QuadMedium.IsPositive.lisaRho6_pos {m : QuadMedium} (hm : m.IsPositive) :
    0 < m.lisaRho6 := by
  rw [QuadMedium.lisaRho6_def]
  exact inv_pos.mpr (mul_pos (by norm_num) (add_pos (inv_pos.mpr (hm.1 0)) (inv_pos.mpr (hm.1 1))))

/-- Positivity of `m.lisaRho7` when `m.IsPositive`. -/
theorem QuadMedium.IsPositive.lisaRho7_pos {m : QuadMedium} (hm : m.IsPositive) :
    0 < m.lisaRho7 := by
  rw [QuadMedium.lisaRho7_def]
  exact inv_pos.mpr (mul_pos (by norm_num) (add_pos (inv_pos.mpr (hm.1 1)) (inv_pos.mpr (hm.1 2))))

/-- Positivity of `m.lisaRho8` when `m.IsPositive`. -/
theorem QuadMedium.IsPositive.lisaRho8_pos {m : QuadMedium} (hm : m.IsPositive) :
    0 < m.lisaRho8 := by
  rw [QuadMedium.lisaRho8_def]
  exact inv_pos.mpr (mul_pos (by norm_num) (add_pos (inv_pos.mpr (hm.1 2)) (inv_pos.mpr (hm.1 3))))

/-- Homogeneous four-cell medium with constant density `ρ₀` and bulk modulus `μ₀`. -/
def QuadMedium.homog (ρ₀ μ₀ : ℝ) : QuadMedium :=
  ⟨fun _ ↦ ρ₀, fun _ ↦ μ₀⟩

/-- Vertical-interface two-layer medium with left properties `(ρl, μl)` in quadrants `2, 3` and
right properties `(ρr, μr)` in quadrants `1, 4`. -/
def QuadMedium.multilayer (ρl μl ρr μr : ℝ) : QuadMedium :=
  ⟨![ρr, ρl, ρl, ρr], ![μr, μl, μl, μr]⟩

/-- Definitional unfolding of `QuadMedium.homog`. -/
theorem QuadMedium.homog_def (ρ₀ μ₀ : ℝ) :
    QuadMedium.homog ρ₀ μ₀ = ⟨fun _ ↦ ρ₀, fun _ ↦ μ₀⟩ := rfl

/-- Definitional unfolding of `QuadMedium.multilayer`. -/
theorem QuadMedium.multilayer_def (ρl μl ρr μr : ℝ) :
    QuadMedium.multilayer ρl μl ρr μr = ⟨![ρr, ρl, ρl, ρr], ![μr, μl, μl, μr]⟩ := rfl

/-- Positivity for `QuadMedium.homog`. -/
theorem QuadMedium.isPositive_homog {ρ₀ μ₀ : ℝ} (hρ : 0 < ρ₀) (hμ : 0 < μ₀) :
    (QuadMedium.homog ρ₀ μ₀).IsPositive :=
  ⟨fun _ ↦ hρ, fun _ ↦ hμ⟩

/-- Positivity for `QuadMedium.multilayer`. -/
theorem QuadMedium.isPositive_multilayer {ρl μl ρr μr : ℝ}
    (hρl : 0 < ρl) (hμl : 0 < μl) (hρr : 0 < ρr) (hμr : 0 < μr) :
    (QuadMedium.multilayer ρl μl ρr μr).IsPositive := by
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩ <;> fin_cases k <;> simpa [QuadMedium.multilayer]

/-- Concrete vertical-interface medium from Examples 3 and 5 (`ρ_l = μ_l = 1`, `ρ_r = μ_r = 2`). -/
def ex3InterfaceMedium : QuadMedium := QuadMedium.multilayer 1 1 2 2

/-- Definitional unfolding of `ex3InterfaceMedium`. -/
theorem ex3InterfaceMedium_def : ex3InterfaceMedium = QuadMedium.multilayer 1 1 2 2 := rfl

/-- Positivity of `ex3InterfaceMedium`. -/
theorem isPositive_ex3InterfaceMedium : ex3InterfaceMedium.IsPositive :=
  QuadMedium.isPositive_multilayer (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Concrete strictly heterogeneous four-quadrant medium with four distinct densities and bulk
moduli. -/
def fourDistinctMedium : QuadMedium := ⟨![1, 2, 3, 4], ![2, 3, 5, 7]⟩

/-- Definitional unfolding of `fourDistinctMedium`. -/
theorem fourDistinctMedium_def : fourDistinctMedium = ⟨![1, 2, 3, 4], ![2, 3, 5, 7]⟩ := rfl

/-- Positivity of `fourDistinctMedium`. -/
theorem isPositive_fourDistinctMedium : fourDistinctMedium.IsPositive := by
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩ <;> fin_cases k <;> norm_num [fourDistinctMedium]

end QuadMedia

/-! ### 3. PML Damping Profiles and Section 4 Benchmark Functions -/

section PMLAndBenchmarks

/-- Coordinate-separable PML damping profile `(λ_x(x), λ_y(y))`. -/
@[ext]
structure PMLDamping where
  /-- Damping coefficient in the `x`-direction. -/
  dampX : ℝ → ℝ
  /-- Damping coefficient in the `y`-direction. -/
  dampY : ℝ → ℝ

/-- Zero (undamped interior) PML profile. -/
def PMLDamping.zero : PMLDamping := ⟨fun _ ↦ 0, fun _ ↦ 0⟩

/-- Definitional unfolding of `PMLDamping.zero`. -/
theorem PMLDamping.zero_def : PMLDamping.zero = ⟨fun _ ↦ 0, fun _ ↦ 0⟩ := rfl

/-- Evaluation of `PMLDamping.zero.dampX`. -/
@[simp, grind =]
theorem PMLDamping.zero_dampX (x : ℝ) : PMLDamping.zero.dampX x = 0 := rfl

/-- Evaluation of `PMLDamping.zero.dampY`. -/
@[simp, grind =]
theorem PMLDamping.zero_dampY (y : ℝ) : PMLDamping.zero.dampY y = 0 := rfl

/-- Maximum damping scaling `λ_max = -c log(R) (m + 1) / (x_max - x_0)^{m+1}` from Section 3.2. -/
def pmlLambdaMax (c R : ℝ) (m : ℕ) (x₀ xMax : ℝ) : ℝ :=
  -(c * Real.log R * ((m : ℝ) + 1)) / (xMax - x₀) ^ (m + 1)

/-- Polynomial PML damping function `λ(x) = λ_max (x - x_0)^m` from Section 3.2. -/
def pmlDampingPoly (c R : ℝ) (m : ℕ) (x₀ xMax x : ℝ) : ℝ :=
  pmlLambdaMax c R m x₀ xMax * (x - x₀) ^ m

/-- Definitional unfolding of `pmlLambdaMax`. -/
theorem pmlLambdaMax_def (c R : ℝ) (m : ℕ) (x₀ xMax : ℝ) :
    pmlLambdaMax c R m x₀ xMax =
      -(c * Real.log R * ((m : ℝ) + 1)) / (xMax - x₀) ^ (m + 1) := rfl

/-- Definitional unfolding of `pmlDampingPoly`. -/
theorem pmlDampingPoly_def (c R : ℝ) (m : ℕ) (x₀ xMax x : ℝ) :
    pmlDampingPoly c R m x₀ xMax x = pmlLambdaMax c R m x₀ xMax * (x - x₀) ^ m := rfl

/-- Exact manufactured wave solution `U(x,y,t) = cos(10πx+1) cos(10πy+2) cos(10π√2 t+3)` from
Examples 1 and 2. -/
def exactWaveSol (t : ℝ) (p : Space2D) : ℝ :=
  Real.cos (10 * Real.pi * p 0 + 1) * Real.cos (10 * Real.pi * p 1 + 2) *
    Real.cos (10 * Real.pi * Real.sqrt 2 * t + 3)

/-- Definitional unfolding of `exactWaveSol`. -/
theorem exactWaveSol_def (t : ℝ) (p : Space2D) :
    exactWaveSol t p =
      Real.cos (10 * Real.pi * p 0 + 1) * Real.cos (10 * Real.pi * p 1 + 2) *
        Real.cos (10 * Real.pi * Real.sqrt 2 * t + 3) := rfl

/-- Non-constant bulk modulus `μ(x, y) = 1 + (1/2) cos(2πx) cos(2πy)` from Example 2. -/
def nonConstBulkModulus (p : Space2D) : ℝ :=
  1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * p 0) * Real.cos (2 * Real.pi * p 1)

/-- Definitional unfolding of `nonConstBulkModulus`. -/
theorem nonConstBulkModulus_def (p : Space2D) :
    nonConstBulkModulus p =
      1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * p 0) * Real.cos (2 * Real.pi * p 1) := rfl

/-- Source function `f(x,y,t) = (10π)² cos(2πx) cos(2πy) U(x,y,t)` from Example 2. -/
def ex2Source (t : ℝ) (p : Space2D) : ℝ :=
  (10 * Real.pi) ^ 2 * Real.cos (2 * Real.pi * p 0) * Real.cos (2 * Real.pi * p 1) *
    exactWaveSol t p

/-- Definitional unfolding of `ex2Source`. -/
theorem ex2Source_def (t : ℝ) (p : Space2D) :
    ex2Source t p =
      (10 * Real.pi) ^ 2 * Real.cos (2 * Real.pi * p 0) * Real.cos (2 * Real.pi * p 1) *
        exactWaveSol t p := rfl

/-- Gaussian–cosine point-source approximation `f(x,y,t) = (1/(2π)) exp(-(x²+y²)/2) cos t` from
Examples 3 and 4. -/
def gaussianCosSource (t : ℝ) (p : Space2D) : ℝ :=
  (2 * Real.pi)⁻¹ * Real.exp (-((p 0) ^ 2 + (p 1) ^ 2) / 2) * Real.cos t

/-- Definitional unfolding of `gaussianCosSource`. -/
theorem gaussianCosSource_def (t : ℝ) (p : Space2D) :
    gaussianCosSource t p =
      (2 * Real.pi)⁻¹ * Real.exp (-((p 0) ^ 2 + (p 1) ^ 2) / 2) * Real.cos t := rfl

end PMLAndBenchmarks

end

end Papers.arxiv_2411_12443
