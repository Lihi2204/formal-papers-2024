module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anders Melander, Wojciech Laskowski,
   Spencer J. Sherwin, and Allan P. Engsig-Karup, "A p-Multigrid Accelerated Nodal Spectral
   Element Method for Free-Surface Incompressible Navier-Stokes Model of Nonlinear Water
   Waves", arXiv:2411.14977 (2024-11-22), https://arxiv.org/abs/2411.14977v1. Original paper
   copyright (c) 2024 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and derivations translated and formalized in Lean 4 (licensed under Apache-2.0);
   no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Governing Equations for Free-Surface Incompressible Navier-Stokes Water Waves

This module formalizes the two-dimensional physical-domain governing equations, boundary
conditions, and hydrostatic-dynamic pressure decomposition for free-surface incompressible
Navier-Stokes water waves from Melander, Laskowski, Sherwin, and Engsig-Karup
(`arXiv:2411.14977`, Section 2 and Subsection 2.1).

## Main declarations (in `Papers.arxiv_2411_14977`)

- **2D Physical Coordinates and Differential Operators**: `toPhys2D`, `dtScalar`, `dxScalar`,
  `dzScalar`, `dxxScalar`, `dxzScalar`, `dzxScalar`, `dzzScalar`, `dxzScalar_eq_dzxScalar`,
  `physGrad`, `physDiv`, `physLaplacian`, `physConvective`.
- **Fluid Domain and Boundary Geometry**: `fluidDomain2D`, `freeSurfaceGraph`, `bathymetryGraph`,
  `waterDepth`, `freeSurfaceGraph_subset_fluidDomain2D`,
  `bathymetryGraph_subset_fluidDomain2D`.
- **Governing Equations and Boundary Conditions**: `IsIncompressible2D`, `IsMomentumINSE2D`,
  `HasKinematicFreeSurfaceBC`, `HasNormalSlipBC`, `HasBathymetrySlipBC`,
  `HasFreeSurfacePressureBC`, `IsFreeSurfaceINSE2D`.
- **Hydrostatic-Dynamic Pressure Splitting**: `hydrostaticPressure`, `dynamicPressure`,
  `hydrostaticPressure_add_dynamicPressure`, `hydrostaticPressure_freeSurface_eq_zero`,
  `dynamicPressure_freeSurface_eq_zero_iff`, `dxScalar_hydrostaticPressure`,
  `dzScalar_hydrostaticPressure`, `neg_inv_rho_dzScalar_hydrostaticPressure_sub_gravity`,
  `isMomentumINSE2D_dynamicPressure_iff`.
- **Intended-Domain Witnesses**: `witness_hydrostatic_curvedBathymetry`,
  `shearFlow_isFreeSurfaceINSE2D`, `witness_viscous_shear_freeSurfaceINSE2D`,
  `witness_compressible_violates_isIncompressible2D`.

## Source correspondence

- Fluid domain $\Omega$, free surface $\Gamma_{FS}$, bathymetry $\Gamma_b$, and time interval
  $T$ (`sn-article.tex:138-148`):
  `fluidDomain2D`, `freeSurfaceGraph`, `bathymetryGraph`, `waterDepth`.
- Mass conservation Eq. (1a) (`sn-article.tex:152`): `IsIncompressible2D`.
- Momentum equations Eq. (1b) (`sn-article.tex:154-156`): `IsMomentumINSE2D`.
- Kinematic free-surface boundary condition Eq. (1c) (`sn-article.tex:158-162`):
  `HasKinematicFreeSurfaceBC`.
- Impermeability slip condition on solid boundaries and bathymetry (`sn-article.tex:170-173`):
  `HasNormalSlipBC`, `HasBathymetrySlipBC`.
- Free-surface reference pressure `p = 0` on $\Gamma_{FS}$ (`sn-article.tex:174-177`):
  `HasFreeSurfacePressureBC`.
- Hydrostatic-dynamic pressure splitting Eq. (4) and surface vanishing
  (`sn-article.tex:178-187`): `hydrostaticPressure`, `dynamicPressure`,
  `hydrostaticPressure_add_dynamicPressure`, `hydrostaticPressure_freeSurface_eq_zero`,
  `dynamicPressure_freeSurface_eq_zero_iff`, `dxScalar_hydrostaticPressure`,
  `dzScalar_hydrostaticPressure`, `neg_inv_rho_dzScalar_hydrostaticPressure_sub_gravity`,
  `isMomentumINSE2D_dynamicPressure_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_14977

/-! ### 2D Physical Coordinates -/

section PhysicalCoordinates

/-- Embeds planar physical coordinates `(x, z)` into `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def toPhys2D (x z : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 ↦ if i = 0 then x else z)

lemma toPhys2D_def (x z : ℝ) :
    toPhys2D x z =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 ↦ if i = 0 then x else z) := by rfl

@[simp, grind =]
lemma toPhys2D_apply (x z : ℝ) (i : Fin 2) : toPhys2D x z i = if i = 0 then x else z := by rfl

@[grind =]
lemma toPhys2D_zero (x z : ℝ) : toPhys2D x z 0 = x := by rfl

@[grind =]
lemma toPhys2D_one (x z : ℝ) : toPhys2D x z 1 = z := by rfl

@[simp, grind =]
lemma toPhys2D_eta (y : EuclideanSpace ℝ (Fin 2)) : toPhys2D (y 0) (y 1) = y := by
  ext i; fin_cases i <;> rfl

@[simp, grind =]
lemma toPhys2D_eq_zero_iff (x z : ℝ) : toPhys2D x z = 0 ↔ x = 0 ∧ z = 0 := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h,
      by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h⟩
  · rintro ⟨rfl, rfl⟩; ext i; fin_cases i <;> simp

@[simp, grind =]
lemma toPhys2D_inj {x₁ z₁ x₂ z₂ : ℝ} :
    toPhys2D x₁ z₁ = toPhys2D x₂ z₂ ↔ x₁ = x₂ ∧ z₁ = z₂ := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h,
      by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h⟩
  · rintro ⟨rfl, rfl⟩; rfl

end PhysicalCoordinates

/-! ### Pointwise Spacetime Differential Operators -/

section DifferentialOperators

/-- Pointwise time partial derivative `∂_t f(t, y)` of a scalar spacetime field. -/
@[expose] noncomputable def dtScalar (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  deriv (fun τ ↦ f τ y) t

lemma dtScalar_def (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : dtScalar f t y = deriv (fun τ ↦ f τ y) t := by rfl

/-- Pointwise horizontal spatial partial derivative `∂_x f(t, y)` of a scalar spacetime field
along the standard `0`-th coordinate vector of `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def dxScalar (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fderiv ℝ (f t) y (EuclideanSpace.single 0 1)

lemma dxScalar_def (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    dxScalar f t y = fderiv ℝ (f t) y (EuclideanSpace.single 0 1) := by rfl

/-- Pointwise vertical spatial partial derivative `∂_z f(t, y)` of a scalar spacetime field
along the standard `1`-st coordinate vector of `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def dzScalar (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fderiv ℝ (f t) y (EuclideanSpace.single 1 1)

lemma dzScalar_def (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    dzScalar f t y = fderiv ℝ (f t) y (EuclideanSpace.single 1 1) := by rfl

/-- Second horizontal partial derivative `∂_{xx} f(t, y)`. -/
@[expose] noncomputable def dxxScalar (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  dxScalar (dxScalar f) t y

lemma dxxScalar_def (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : dxxScalar f t y = dxScalar (dxScalar f) t y := by rfl

/-- Mixed second partial derivative `∂_x (∂_z f)(t, y)`. -/
@[expose] noncomputable def dxzScalar (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  dxScalar (dzScalar f) t y

lemma dxzScalar_def (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : dxzScalar f t y = dxScalar (dzScalar f) t y := by rfl

/-- Mixed second partial derivative `∂_z (∂_x f)(t, y)`. -/
@[expose] noncomputable def dzxScalar (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  dzScalar (dxScalar f) t y

lemma dzxScalar_def (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : dzxScalar f t y = dzScalar (dxScalar f) t y := by rfl

/-- Second vertical partial derivative `∂_{zz} f(t, y)`. -/
@[expose] noncomputable def dzzScalar (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  dzScalar (dzScalar f) t y

lemma dzzScalar_def (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : dzzScalar f t y = dzScalar (dzScalar f) t y := by rfl

/-- Spatial gradient vector `(∂_x f, ∂_z f)` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def physGrad (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  toPhys2D (dxScalar f t y) (dzScalar f t y)

lemma physGrad_def (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    physGrad f t y = toPhys2D (dxScalar f t y) (dzScalar f t y) := by rfl

@[simp, grind =]
lemma physGrad_apply (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    physGrad f t y i = if i = 0 then dxScalar f t y else dzScalar f t y := by rfl

@[grind =]
lemma physGrad_zero (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : physGrad f t y 0 = dxScalar f t y := by rfl

@[grind =]
lemma physGrad_one (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : physGrad f t y 1 = dzScalar f t y := by rfl

/-- Spatial divergence `∇ · (u, w) = ∂_x u + ∂_z w`. -/
@[expose] noncomputable def physDiv (u w : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  dxScalar u t y + dzScalar w t y

lemma physDiv_def (u w : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    physDiv u w t y = dxScalar u t y + dzScalar w t y := by rfl

/-- Scalar spatial Laplacian `∇² f = ∂_{xx} f + ∂_{zz} f`. -/
@[expose] noncomputable def physLaplacian (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  dxxScalar f t y + dzzScalar f t y

lemma physLaplacian_def (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    physLaplacian f t y = dxxScalar f t y + dzzScalar f t y := by rfl

/-- Scalar convective derivative `(u, w) · ∇ f = u ∂_x f + w ∂_z f`. -/
@[expose] noncomputable def physConvective (u w f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  u t y * dxScalar f t y + w t y * dzScalar f t y

lemma physConvective_def (u w f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    physConvective u w f t y = u t y * dxScalar f t y + w t y * dzScalar f t y := by rfl

/-! #### `dtScalar` API -/

@[simp] lemma dtScalar_const (c : ℝ) (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    dtScalar (fun _ _ ↦ c) t y = 0 := by simp [dtScalar_def]

@[simp] lemma dtScalar_const_time (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    dtScalar (fun _ z ↦ g z) t y = 0 := by simp [dtScalar_def]

@[simp] lemma dtScalar_neg (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    dtScalar (fun τ z ↦ -f τ z) t y = -dtScalar f t y := by simp [dtScalar_def]

lemma dtScalar_smul (c : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    dtScalar (fun τ z ↦ c • f τ z) t y = c • dtScalar f t y := by simp [dtScalar_def]

@[simp] lemma dtScalar_const_mul (c : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    dtScalar (fun τ z ↦ c * f τ z) t y = c * dtScalar f t y := dtScalar_smul c f t y

/-- Additivity of `dtScalar` for functions differentiable in time at `(t, y)`. -/
theorem dtScalar_add {f g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ (fun τ ↦ f τ y) t)
    (hg : DifferentiableAt ℝ (fun τ ↦ g τ y) t) :
    dtScalar (fun τ z ↦ f τ z + g τ z) t y = dtScalar f t y + dtScalar g t y := by
  rw [dtScalar_def, dtScalar_def, dtScalar_def]; exact deriv_add hf hg

/-- Subtraction linearity of `dtScalar` for functions differentiable in time at `(t, y)`. -/
theorem dtScalar_sub {f g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ (fun τ ↦ f τ y) t)
    (hg : DifferentiableAt ℝ (fun τ ↦ g τ y) t) :
    dtScalar (fun τ z ↦ f τ z - g τ z) t y = dtScalar f t y - dtScalar g t y := by
  rw [dtScalar_def, dtScalar_def, dtScalar_def]; exact deriv_sub hf hg

/-- Product rule for `dtScalar`. -/
theorem dtScalar_mul {f g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ (fun τ ↦ f τ y) t)
    (hg : DifferentiableAt ℝ (fun τ ↦ g τ y) t) :
    dtScalar (fun τ z ↦ f τ z * g τ z) t y =
      dtScalar f t y * g t y + f t y * dtScalar g t y := by
  rw [dtScalar_def, dtScalar_def, dtScalar_def]; exact deriv_mul hf hg

/-- Evaluates `dtScalar` from an explicit `HasDerivAt` witness in time. -/
theorem dtScalar_eq_of_hasDerivAt {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {t v : ℝ} {y : EuclideanSpace ℝ (Fin 2)} (hf : HasDerivAt (fun τ ↦ f τ y) v t) :
    dtScalar f t y = v := hf.deriv

/-- Local time congruence for `dtScalar`. -/
theorem dtScalar_congr_eventuallyEq {f g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (h : (fun τ ↦ f τ y) =ᶠ[nhds t] (fun τ ↦ g τ y)) :
    dtScalar f t y = dtScalar g t y := h.deriv_eq

/-! #### Spatial Directional Derivative Helpers and `dxScalar` / `dzScalar` API -/

private noncomputable def coordProj (j : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj j

private lemma dirDeriv_const (i : Fin 2) (c : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c) y (EuclideanSpace.single i 1) = 0 := by
  simp

private lemma dirDeriv_neg (i : Fin 2) (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun z ↦ -f t z) y (EuclideanSpace.single i 1) =
      -(fderiv ℝ (f t) y (EuclideanSpace.single i 1)) := by
  change fderiv ℝ (-f t) y _ = _
  rw [fderiv_neg, neg_apply]

private lemma dirDeriv_smul (i : Fin 2) (c : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun z ↦ c • f t z) y (EuclideanSpace.single i 1) =
      c • fderiv ℝ (f t) y (EuclideanSpace.single i 1) := by
  change fderiv ℝ (c • f t) y _ = _
  rw [fderiv_const_smul_field, Pi.smul_apply, smul_apply]

private lemma dirDeriv_add (i : Fin 2) {f g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ (f t) y) (hg : DifferentiableAt ℝ (g t) y) :
    fderiv ℝ (fun z ↦ f t z + g t z) y (EuclideanSpace.single i 1) =
      fderiv ℝ (f t) y (EuclideanSpace.single i 1) +
        fderiv ℝ (g t) y (EuclideanSpace.single i 1) := by
  change fderiv ℝ (f t + g t) y _ = _
  rw [fderiv_add hf hg, add_apply]

private lemma dirDeriv_sub (i : Fin 2) {f g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ (f t) y) (hg : DifferentiableAt ℝ (g t) y) :
    fderiv ℝ (fun z ↦ f t z - g t z) y (EuclideanSpace.single i 1) =
      fderiv ℝ (f t) y (EuclideanSpace.single i 1) -
        fderiv ℝ (g t) y (EuclideanSpace.single i 1) := by
  change fderiv ℝ (f t - g t) y _ = _
  rw [fderiv_sub hf hg, sub_apply]

private lemma dirDeriv_mul (i : Fin 2) {f g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ (f t) y) (hg : DifferentiableAt ℝ (g t) y) :
    fderiv ℝ (fun z ↦ f t z * g t z) y (EuclideanSpace.single i 1) =
      fderiv ℝ (f t) y (EuclideanSpace.single i 1) * g t y +
        f t y * fderiv ℝ (g t) y (EuclideanSpace.single i 1) := by
  rw [fderiv_fun_mul hf hg]
  simp [mul_comm, add_comm]

private lemma dirDeriv_coord (i j : Fin 2) (y : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z j) y (EuclideanSpace.single i 1) =
      if j = i then 1 else 0 := by
  have hproj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z j) (coordProj j) y :=
    (coordProj j).hasFDerivAt
  simp [hproj.fderiv, coordProj]

private lemma dirDeriv_comp_other_coord {i j : Fin 2} (hij : i ≠ j) (g : ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ g (z j)) y (EuclideanSpace.single i 1) = 0 := by
  by_cases hdiff : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ g (z j)) y
  · have harg : HasDerivAt (fun s : ℝ ↦ y + s • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add y
    have h0 : y + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ) = y := by simp
    have hdiff0 : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ g (z j))
        (y + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
      rwa [h0]
    have hline : HasDerivAt (fun s : ℝ ↦ g ((y + s • EuclideanSpace.single i (1 : ℝ)) j))
        (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ g (z j)) y
          (EuclideanSpace.single i 1)) 0 := by
      have hc := hdiff0.hasFDerivAt.comp_hasDerivAt 0 harg
      rw [h0] at hc
      exact hc
    have hconst :
        (fun s : ℝ ↦ g ((y + s • EuclideanSpace.single i (1 : ℝ)) j)) = fun _ ↦ g (y j) := by
      ext s; simp [EuclideanSpace.single, PiLp.add_apply, PiLp.smul_apply, hij.symm]
    rw [hconst] at hline
    exact hline.unique (hasDerivAt_const 0 (g (y j)))
  · rw [fderiv_zero_of_not_differentiableAt hdiff, zero_apply]

private lemma dirDeriv_comp_same_coord (i : Fin 2) {g : ℝ → ℝ} {g' : ℝ}
    {y : EuclideanSpace ℝ (Fin 2)} (hg : HasDerivAt g g' (y i)) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ g (z i)) y (EuclideanSpace.single i 1) = g' := by
  have hcomp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ g (z i))
      (ContinuousLinearMap.toSpanSingleton ℝ g' ∘SL coordProj i) y :=
    hg.hasFDerivAt.comp y (coordProj i).hasFDerivAt
  rw [hcomp.fderiv]
  simp [coordProj]

@[simp]
lemma dxScalar_const (c : ℝ) (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    dxScalar (fun _ _ ↦ c) t y = 0 :=
  dirDeriv_const 0 c y

@[simp]
lemma dxScalar_neg (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    dxScalar (fun τ z ↦ -f τ z) t y = -dxScalar f t y :=
  dirDeriv_neg 0 f t y

lemma dxScalar_smul (c : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    dxScalar (fun τ z ↦ c • f τ z) t y = c • dxScalar f t y :=
  dirDeriv_smul 0 c f t y

@[simp]
lemma dxScalar_const_mul (c : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    dxScalar (fun τ z ↦ c * f τ z) t y = c * dxScalar f t y :=
  dxScalar_smul c f t y

/-- Additivity of `dxScalar` for functions differentiable in space at `(t, y)`. -/
theorem dxScalar_add {f g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ (f t) y) (hg : DifferentiableAt ℝ (g t) y) :
    dxScalar (fun τ z ↦ f τ z + g τ z) t y = dxScalar f t y + dxScalar g t y :=
  dirDeriv_add 0 hf hg

/-- Subtraction linearity of `dxScalar` for functions differentiable in space at `(t, y)`. -/
theorem dxScalar_sub {f g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ (f t) y) (hg : DifferentiableAt ℝ (g t) y) :
    dxScalar (fun τ z ↦ f τ z - g τ z) t y = dxScalar f t y - dxScalar g t y :=
  dirDeriv_sub 0 hf hg

/-- Product rule for `dxScalar`. -/
theorem dxScalar_mul {f g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ (f t) y) (hg : DifferentiableAt ℝ (g t) y) :
    dxScalar (fun τ z ↦ f τ z * g τ z) t y =
      dxScalar f t y * g t y + f t y * dxScalar g t y :=
  dirDeriv_mul 0 hf hg

@[simp] lemma dxScalar_coord_x (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    dxScalar (fun _ z ↦ z 0) t y = 1 := by simpa [dxScalar_def] using dirDeriv_coord 0 0 y

@[simp] lemma dxScalar_coord_z (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    dxScalar (fun _ z ↦ z 1) t y = 0 := by simpa [dxScalar_def] using dirDeriv_coord 0 1 y

/-- Any function depending only on the vertical coordinate `z = y 1` has zero horizontal
derivative `dxScalar`. -/
@[simp] theorem dxScalar_comp_coord1 (g : ℝ → ℝ → ℝ) (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    dxScalar (fun τ z ↦ g τ (z 1)) t y = 0 :=
  dirDeriv_comp_other_coord (by decide : (0 : Fin 2) ≠ 1) (g t) y

/-- Evaluates `dxScalar` on a function of the horizontal coordinate `x = y 0` from a `HasDerivAt`
witness. -/
theorem dxScalar_comp_coord0 {g : ℝ → ℝ → ℝ} {g' : ℝ}
    {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)} (hg : HasDerivAt (g t) g' (y 0)) :
    dxScalar (fun τ z ↦ g τ (z 0)) t y = g' := dirDeriv_comp_same_coord 0 hg

/-- Evaluates `dxScalar` from an explicit spatial `HasFDerivAt` witness. -/
theorem dxScalar_eq_of_hasFDerivAt {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hf : HasFDerivAt (f t) L y) : dxScalar f t y = L (EuclideanSpace.single 0 1) := by
  rw [dxScalar_def, hf.fderiv]

/-- Local spatial congruence for `dxScalar`. -/
theorem dxScalar_congr_eventuallyEq {f g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)} (h : f t =ᶠ[nhds y] g t) :
    dxScalar f t y = dxScalar g t y := by simp only [dxScalar_def, h.fderiv_eq]

/-- Expresses `dxScalar f t y` as the 1D horizontal slice derivative
`deriv (fun x ↦ f t (toPhys2D x (y 1))) (y 0)` when `f t` is spatially differentiable at `y`. -/
theorem dxScalar_eq_deriv_toPhys2D {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ (f t) y) :
    dxScalar f t y = deriv (fun x ↦ f t (toPhys2D x (y 1))) (y 0) := by
  have hcurve : HasDerivAt (fun x : ℝ ↦ toPhys2D x (y 1)) (EuclideanSpace.single 0 1) (y 0) := by
    have hfun : (fun x : ℝ ↦ toPhys2D x (y 1)) =
        fun x ↦ toPhys2D (0 : ℝ) (y 1) + x • EuclideanSpace.single 0 (1 : ℝ) := by
      ext x i; fin_cases i <;> simp [EuclideanSpace.single]
    rw [hfun]
    simpa using ((hasDerivAt_id (y 0)).smul_const (EuclideanSpace.single 0 (1 : ℝ))).const_add
      (toPhys2D 0 (y 1))
  have hy0 : toPhys2D (y 0) (y 1) = y := toPhys2D_eta y
  have hf' : DifferentiableAt ℝ (f t) (toPhys2D (y 0) (y 1)) := by rwa [hy0]
  have hcomp := hf'.hasFDerivAt.comp_hasDerivAt (y 0) hcurve
  rw [hy0] at hcomp
  exact (dxScalar_eq_of_hasFDerivAt hf.hasFDerivAt).trans hcomp.deriv.symm

@[simp] lemma dzScalar_const (c : ℝ) (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    dzScalar (fun _ _ ↦ c) t y = 0 := dirDeriv_const 1 c y

@[simp] lemma dzScalar_neg (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    dzScalar (fun τ z ↦ -f τ z) t y = -dzScalar f t y := dirDeriv_neg 1 f t y

lemma dzScalar_smul (c : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    dzScalar (fun τ z ↦ c • f τ z) t y = c • dzScalar f t y := dirDeriv_smul 1 c f t y

@[simp] lemma dzScalar_const_mul (c : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    dzScalar (fun τ z ↦ c * f τ z) t y = c * dzScalar f t y := dzScalar_smul c f t y

/-- Additivity of `dzScalar` for functions differentiable in space at `(t, y)`. -/
theorem dzScalar_add {f g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ (f t) y) (hg : DifferentiableAt ℝ (g t) y) :
    dzScalar (fun τ z ↦ f τ z + g τ z) t y = dzScalar f t y + dzScalar g t y :=
  dirDeriv_add 1 hf hg

/-- Subtraction linearity of `dzScalar` for functions differentiable in space at `(t, y)`. -/
theorem dzScalar_sub {f g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ (f t) y) (hg : DifferentiableAt ℝ (g t) y) :
    dzScalar (fun τ z ↦ f τ z - g τ z) t y = dzScalar f t y - dzScalar g t y :=
  dirDeriv_sub 1 hf hg

/-- Product rule for `dzScalar`. -/
theorem dzScalar_mul {f g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ (f t) y) (hg : DifferentiableAt ℝ (g t) y) :
    dzScalar (fun τ z ↦ f τ z * g τ z) t y =
      dzScalar f t y * g t y + f t y * dzScalar g t y := dirDeriv_mul 1 hf hg

@[simp] lemma dzScalar_coord_x (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    dzScalar (fun _ z ↦ z 0) t y = 0 := by simpa [dzScalar_def] using dirDeriv_coord 1 0 y

@[simp] lemma dzScalar_coord_z (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    dzScalar (fun _ z ↦ z 1) t y = 1 := by simpa [dzScalar_def] using dirDeriv_coord 1 1 y

/-- Any function depending only on the horizontal coordinate `x = y 0` has zero vertical
derivative `dzScalar`. -/
@[simp] theorem dzScalar_comp_coord0 (g : ℝ → ℝ → ℝ) (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    dzScalar (fun τ z ↦ g τ (z 0)) t y = 0 :=
  dirDeriv_comp_other_coord (by decide : (1 : Fin 2) ≠ 0) (g t) y

/-- Evaluates `dzScalar` on a function of the vertical coordinate `z = y 1` from a `HasDerivAt`
witness. -/
theorem dzScalar_comp_coord1 {g : ℝ → ℝ → ℝ} {g' : ℝ}
    {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)} (hg : HasDerivAt (g t) g' (y 1)) :
    dzScalar (fun τ z ↦ g τ (z 1)) t y = g' := dirDeriv_comp_same_coord 1 hg

/-- Evaluates `dzScalar` from an explicit spatial `HasFDerivAt` witness. -/
theorem dzScalar_eq_of_hasFDerivAt {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hf : HasFDerivAt (f t) L y) : dzScalar f t y = L (EuclideanSpace.single 1 1) := by
  rw [dzScalar_def, hf.fderiv]

/-- Local spatial congruence for `dzScalar`. -/
theorem dzScalar_congr_eventuallyEq {f g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)} (h : f t =ᶠ[nhds y] g t) :
    dzScalar f t y = dzScalar g t y := by simp only [dzScalar_def, h.fderiv_eq]

/-- Expresses `dzScalar f t y` as the 1D vertical slice derivative
`deriv (fun z ↦ f t (toPhys2D (y 0) z)) (y 1)` when `f t` is spatially differentiable at `y`. -/
theorem dzScalar_eq_deriv_toPhys2D {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ (f t) y) :
    dzScalar f t y = deriv (fun z ↦ f t (toPhys2D (y 0) z)) (y 1) := by
  have hcurve : HasDerivAt (fun z : ℝ ↦ toPhys2D (y 0) z) (EuclideanSpace.single 1 1) (y 1) := by
    have hfun : (fun z : ℝ ↦ toPhys2D (y 0) z) =
        fun z ↦ toPhys2D (y 0) (0 : ℝ) + z • EuclideanSpace.single 1 (1 : ℝ) := by
      ext z i; fin_cases i <;> simp [EuclideanSpace.single]
    rw [hfun]
    simpa using ((hasDerivAt_id (y 1)).smul_const (EuclideanSpace.single 1 (1 : ℝ))).const_add
      (toPhys2D (y 0) 0)
  have hy0 : toPhys2D (y 0) (y 1) = y := toPhys2D_eta y
  have hf' : DifferentiableAt ℝ (f t) (toPhys2D (y 0) (y 1)) := by rwa [hy0]
  have hcomp := hf'.hasFDerivAt.comp_hasDerivAt (y 1) hcurve
  rw [hy0] at hcomp
  exact (dzScalar_eq_of_hasFDerivAt hf.hasFDerivAt).trans hcomp.deriv.symm

/-! #### Second Derivatives, Schwarz Symmetry, Gradient, Divergence, Laplacian, and Convection -/

private lemma differentiableAt_dirDeriv_of_contDiffAt (i : Fin 2)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiffAt ℝ 2 f y) :
    DifferentiableAt ℝ (fun z ↦ fderiv ℝ f z (EuclideanSpace.single i 1)) y :=
  ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
    (differentiableAt_const _)

private lemma dirDeriv2_add (i : Fin 2) {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {y : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) :
    fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ f w + g w) z (EuclideanSpace.single i 1)) y
        (EuclideanSpace.single i 1) =
      fderiv ℝ (fun z ↦ fderiv ℝ f z (EuclideanSpace.single i 1)) y (EuclideanSpace.single i 1) +
        fderiv ℝ (fun z ↦ fderiv ℝ g z (EuclideanSpace.single i 1)) y
          (EuclideanSpace.single i 1) := by
  have hsum : (fun z ↦ fderiv ℝ (fun w ↦ f w + g w) z (EuclideanSpace.single i 1)) =ᶠ[nhds y]
      fun z ↦ fderiv ℝ f z (EuclideanSpace.single i 1) +
        fderiv ℝ g z (EuclideanSpace.single i 1) := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with z hfz hgz
    have hdf := hfz.differentiableAt (by norm_num)
    have hdg := hgz.differentiableAt (by norm_num)
    change fderiv ℝ (f + g) z _ = _
    rw [fderiv_add hdf hdg, add_apply]
  rw [hsum.fderiv_eq]
  change fderiv ℝ ((fun z ↦ fderiv ℝ f z (EuclideanSpace.single i 1)) +
      (fun z ↦ fderiv ℝ g z (EuclideanSpace.single i 1))) y (EuclideanSpace.single i 1) = _
  rw [fderiv_add (differentiableAt_dirDeriv_of_contDiffAt i hf)
      (differentiableAt_dirDeriv_of_contDiffAt i hg), add_apply]

private lemma dirDeriv2_sub (i : Fin 2) {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {y : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) :
    fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ f w - g w) z (EuclideanSpace.single i 1)) y
        (EuclideanSpace.single i 1) =
      fderiv ℝ (fun z ↦ fderiv ℝ f z (EuclideanSpace.single i 1)) y (EuclideanSpace.single i 1) -
        fderiv ℝ (fun z ↦ fderiv ℝ g z (EuclideanSpace.single i 1)) y
          (EuclideanSpace.single i 1) := by
  have hsub : (fun z ↦ fderiv ℝ (fun w ↦ f w - g w) z (EuclideanSpace.single i 1)) =ᶠ[nhds y]
      fun z ↦ fderiv ℝ f z (EuclideanSpace.single i 1) -
        fderiv ℝ g z (EuclideanSpace.single i 1) := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with z hfz hgz
    have hdf := hfz.differentiableAt (by norm_num)
    have hdg := hgz.differentiableAt (by norm_num)
    change fderiv ℝ (f - g) z _ = _
    rw [fderiv_sub hdf hdg, sub_apply]
  rw [hsub.fderiv_eq]
  change fderiv ℝ ((fun z ↦ fderiv ℝ f z (EuclideanSpace.single i 1)) -
      (fun z ↦ fderiv ℝ g z (EuclideanSpace.single i 1))) y (EuclideanSpace.single i 1) = _
  rw [fderiv_sub (differentiableAt_dirDeriv_of_contDiffAt i hf)
      (differentiableAt_dirDeriv_of_contDiffAt i hg), sub_apply]

@[simp] lemma dxxScalar_const (c : ℝ) (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    dxxScalar (fun _ _ ↦ c) t y = 0 := by
  have h : dxScalar (fun _ _ ↦ c) = fun _ _ ↦ 0 := funext fun τ ↦ funext fun z ↦
    dxScalar_const c τ z
  rw [dxxScalar_def, h, dxScalar_const]

@[simp] lemma dzzScalar_const (c : ℝ) (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    dzzScalar (fun _ _ ↦ c) t y = 0 := by
  have h : dzScalar (fun _ _ ↦ c) = fun _ _ ↦ 0 := funext fun τ ↦ funext fun z ↦
    dzScalar_const c τ z
  rw [dzzScalar_def, h, dzScalar_const]

@[simp] lemma dxzScalar_const (c : ℝ) (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    dxzScalar (fun _ _ ↦ c) t y = 0 := by
  have h : dzScalar (fun _ _ ↦ c) = fun _ _ ↦ 0 := funext fun τ ↦ funext fun z ↦
    dzScalar_const c τ z
  rw [dxzScalar_def, h, dxScalar_const]

@[simp] lemma dzxScalar_const (c : ℝ) (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    dzxScalar (fun _ _ ↦ c) t y = 0 := by
  have h : dxScalar (fun _ _ ↦ c) = fun _ _ ↦ 0 := funext fun τ ↦ funext fun z ↦
    dxScalar_const c τ z
  rw [dzxScalar_def, h, dzScalar_const]

@[simp] lemma dxxScalar_neg (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    dxxScalar (fun τ z ↦ -f τ z) t y = -dxxScalar f t y := by
  have h : dxScalar (fun τ z ↦ -f τ z) = fun τ z ↦ -dxScalar f τ z :=
    funext fun τ ↦ funext fun z ↦ dxScalar_neg f τ z
  rw [dxxScalar_def, h, dxScalar_neg, dxxScalar_def]

@[simp] lemma dzzScalar_neg (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    dzzScalar (fun τ z ↦ -f τ z) t y = -dzzScalar f t y := by
  have h : dzScalar (fun τ z ↦ -f τ z) = fun τ z ↦ -dzScalar f τ z :=
    funext fun τ ↦ funext fun z ↦ dzScalar_neg f τ z
  rw [dzzScalar_def, h, dzScalar_neg, dzzScalar_def]

@[simp] lemma dxzScalar_neg (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    dxzScalar (fun τ z ↦ -f τ z) t y = -dxzScalar f t y := by
  have h : dzScalar (fun τ z ↦ -f τ z) = fun τ z ↦ -dzScalar f τ z :=
    funext fun τ ↦ funext fun z ↦ dzScalar_neg f τ z
  rw [dxzScalar_def, h, dxScalar_neg, dxzScalar_def]

@[simp] lemma dzxScalar_neg (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    dzxScalar (fun τ z ↦ -f τ z) t y = -dzxScalar f t y := by
  have h : dxScalar (fun τ z ↦ -f τ z) = fun τ z ↦ -dxScalar f τ z :=
    funext fun τ ↦ funext fun z ↦ dxScalar_neg f τ z
  rw [dzxScalar_def, h, dzScalar_neg, dzxScalar_def]

lemma dxxScalar_smul (c : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    dxxScalar (fun τ z ↦ c • f τ z) t y = c • dxxScalar f t y := by
  have h : dxScalar (fun τ z ↦ c • f τ z) = fun τ z ↦ c • dxScalar f τ z :=
    funext fun τ ↦ funext fun z ↦ dxScalar_smul c f τ z
  rw [dxxScalar_def, h, dxScalar_smul, dxxScalar_def]

@[simp] lemma dxxScalar_const_mul (c : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    dxxScalar (fun τ z ↦ c * f τ z) t y = c * dxxScalar f t y := dxxScalar_smul c f t y

lemma dzzScalar_smul (c : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    dzzScalar (fun τ z ↦ c • f τ z) t y = c • dzzScalar f t y := by
  have h : dzScalar (fun τ z ↦ c • f τ z) = fun τ z ↦ c • dzScalar f τ z :=
    funext fun τ ↦ funext fun z ↦ dzScalar_smul c f τ z
  rw [dzzScalar_def, h, dzScalar_smul, dzzScalar_def]

@[simp] lemma dzzScalar_const_mul (c : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    dzzScalar (fun τ z ↦ c * f τ z) t y = c * dzzScalar f t y := dzzScalar_smul c f t y

lemma dxzScalar_smul (c : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    dxzScalar (fun τ z ↦ c • f τ z) t y = c • dxzScalar f t y := by
  have h : dzScalar (fun τ z ↦ c • f τ z) = fun τ z ↦ c • dzScalar f τ z :=
    funext fun τ ↦ funext fun z ↦ dzScalar_smul c f τ z
  rw [dxzScalar_def, h, dxScalar_smul, dxzScalar_def]

@[simp] lemma dxzScalar_const_mul (c : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    dxzScalar (fun τ z ↦ c * f τ z) t y = c * dxzScalar f t y := dxzScalar_smul c f t y

lemma dzxScalar_smul (c : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    dzxScalar (fun τ z ↦ c • f τ z) t y = c • dzxScalar f t y := by
  have h : dxScalar (fun τ z ↦ c • f τ z) = fun τ z ↦ c • dxScalar f τ z :=
    funext fun τ ↦ funext fun z ↦ dxScalar_smul c f τ z
  rw [dzxScalar_def, h, dzScalar_smul, dzxScalar_def]

@[simp] lemma dzxScalar_const_mul (c : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    dzxScalar (fun τ z ↦ c * f τ z) t y = c * dzxScalar f t y := dzxScalar_smul c f t y

/-- Additivity of `dxxScalar` for `C²` functions at `(t, y)`. -/
theorem dxxScalar_add {f g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiffAt ℝ 2 (f t) y) (hg : ContDiffAt ℝ 2 (g t) y) :
    dxxScalar (fun τ z ↦ f τ z + g τ z) t y = dxxScalar f t y + dxxScalar g t y :=
  dirDeriv2_add 0 hf hg

/-- Subtraction linearity of `dxxScalar` for `C²` functions at `(t, y)`. -/
theorem dxxScalar_sub {f g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiffAt ℝ 2 (f t) y) (hg : ContDiffAt ℝ 2 (g t) y) :
    dxxScalar (fun τ z ↦ f τ z - g τ z) t y = dxxScalar f t y - dxxScalar g t y :=
  dirDeriv2_sub 0 hf hg

/-- Additivity of `dzzScalar` for `C²` functions at `(t, y)`. -/
theorem dzzScalar_add {f g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiffAt ℝ 2 (f t) y) (hg : ContDiffAt ℝ 2 (g t) y) :
    dzzScalar (fun τ z ↦ f τ z + g τ z) t y = dzzScalar f t y + dzzScalar g t y :=
  dirDeriv2_add 1 hf hg

/-- Subtraction linearity of `dzzScalar` for `C²` functions at `(t, y)`. -/
theorem dzzScalar_sub {f g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiffAt ℝ 2 (f t) y) (hg : ContDiffAt ℝ 2 (g t) y) :
    dzzScalar (fun τ z ↦ f τ z - g τ z) t y = dzzScalar f t y - dzzScalar g t y :=
  dirDeriv2_sub 1 hf hg

/-- Symmetry of mixed second partial derivatives `∂_x ∂_z f = ∂_z ∂_x f` for `C²` fields. -/
theorem dxzScalar_eq_dzxScalar {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 2 (f t) y) :
    dxzScalar f t y = dzxScalar f t y := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ (f t)) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsymm := hf.isSymmSndFDerivAt (by norm_num)
  have hstep : ∀ a b : Fin 2,
      fderiv ℝ (fun z ↦ fderiv ℝ (f t) z (EuclideanSpace.single b 1)) y
        (EuclideanSpace.single a 1) =
      fderiv ℝ (fderiv ℝ (f t)) y (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    intro a b
    rw [fderiv_clm_apply hfd (differentiableAt_const (EuclideanSpace.single b 1))]
    simp
  have hdz : dzScalar f t = fun z ↦ fderiv ℝ (f t) z (EuclideanSpace.single 1 1) := rfl
  have hdx : dxScalar f t = fun z ↦ fderiv ℝ (f t) z (EuclideanSpace.single 0 1) := rfl
  rw [dxzScalar_def, dzxScalar_def, dxScalar_def, dzScalar_def, hdz, hdx]
  rw [hstep 0 1, hstep 1 0]
  exact hsymm.eq (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)

@[simp] lemma physGrad_const (c : ℝ) (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    physGrad (fun _ _ ↦ c) t y = 0 := by simp [physGrad_def]

@[simp] lemma physGrad_neg (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    physGrad (fun τ z ↦ -f τ z) t y = -physGrad f t y := by
  ext i; fin_cases i <;> simp [physGrad_def]

lemma physGrad_smul (c : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    physGrad (fun τ z ↦ c • f τ z) t y = c • physGrad f t y := by
  ext i; fin_cases i <;> simp [physGrad_def, smul_eq_mul]

@[simp] lemma physGrad_const_mul (c : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    physGrad (fun τ z ↦ c * f τ z) t y = c • physGrad f t y := physGrad_smul c f t y

/-- Additivity of `physGrad` for spatially differentiable functions at `(t, y)`. -/
theorem physGrad_add {f g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ (f t) y) (hg : DifferentiableAt ℝ (g t) y) :
    physGrad (fun τ z ↦ f τ z + g τ z) t y = physGrad f t y + physGrad g t y := by
  ext i; fin_cases i <;> simp [physGrad_def, dxScalar_add hf hg, dzScalar_add hf hg]

/-- Subtraction linearity of `physGrad` for spatially differentiable functions at `(t, y)`. -/
theorem physGrad_sub {f g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ (f t) y) (hg : DifferentiableAt ℝ (g t) y) :
    physGrad (fun τ z ↦ f τ z - g τ z) t y = physGrad f t y - physGrad g t y := by
  ext i; fin_cases i <;> simp [physGrad_def, dxScalar_sub hf hg, dzScalar_sub hf hg]

/-- Evaluates `physGrad` from an explicit spatial `HasFDerivAt` witness. -/
theorem physGrad_eq_of_hasFDerivAt {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hf : HasFDerivAt (f t) L y) :
    physGrad f t y =
      toPhys2D (L (EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 1 1)) := by
  rw [physGrad_def, dxScalar_eq_of_hasFDerivAt hf, dzScalar_eq_of_hasFDerivAt hf]

@[simp] lemma physDiv_zero (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    physDiv (fun _ _ ↦ 0) (fun _ _ ↦ 0) t y = 0 := by simp [physDiv_def]

@[simp] lemma physDiv_const (c₁ c₂ : ℝ) (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    physDiv (fun _ _ ↦ c₁) (fun _ _ ↦ c₂) t y = 0 := by simp [physDiv_def]

@[simp] lemma physDiv_neg (u w : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    physDiv (fun τ z ↦ -u τ z) (fun τ z ↦ -w τ z) t y = -physDiv u w t y := by
  simp [physDiv_def]; ring

lemma physDiv_smul (c : ℝ) (u w : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    physDiv (fun τ z ↦ c • u τ z) (fun τ z ↦ c • w τ z) t y = c • physDiv u w t y := by
  simp [physDiv_def, smul_eq_mul]; ring

@[simp] lemma physDiv_const_mul (c : ℝ) (u w : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    physDiv (fun τ z ↦ c * u τ z) (fun τ z ↦ c * w τ z) t y = c * physDiv u w t y :=
  physDiv_smul c u w t y

/-- Additivity of `physDiv` for spatially differentiable velocity components at `(t, y)`. -/
theorem physDiv_add {u₁ u₂ w₁ w₂ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hu₁ : DifferentiableAt ℝ (u₁ t) y) (hu₂ : DifferentiableAt ℝ (u₂ t) y)
    (hw₁ : DifferentiableAt ℝ (w₁ t) y) (hw₂ : DifferentiableAt ℝ (w₂ t) y) :
    physDiv (fun τ z ↦ u₁ τ z + u₂ τ z) (fun τ z ↦ w₁ τ z + w₂ τ z) t y =
      physDiv u₁ w₁ t y + physDiv u₂ w₂ t y := by
  simp only [physDiv_def, dxScalar_add hu₁ hu₂, dzScalar_add hw₁ hw₂]; ring

/-- Subtraction linearity of `physDiv` for spatially differentiable velocity components at
`(t, y)`. -/
theorem physDiv_sub {u₁ u₂ w₁ w₂ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hu₁ : DifferentiableAt ℝ (u₁ t) y) (hu₂ : DifferentiableAt ℝ (u₂ t) y)
    (hw₁ : DifferentiableAt ℝ (w₁ t) y) (hw₂ : DifferentiableAt ℝ (w₂ t) y) :
    physDiv (fun τ z ↦ u₁ τ z - u₂ τ z) (fun τ z ↦ w₁ τ z - w₂ τ z) t y =
      physDiv u₁ w₁ t y - physDiv u₂ w₂ t y := by
  simp only [physDiv_def, dxScalar_sub hu₁ hu₂, dzScalar_sub hw₁ hw₂]; ring

/-- Evaluates `physDiv` from explicit spatial `HasFDerivAt` witnesses. -/
theorem physDiv_eq_of_hasFDerivAt {u w : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {Lu Lw : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hu : HasFDerivAt (u t) Lu y) (hw : HasFDerivAt (w t) Lw y) :
    physDiv u w t y = Lu (EuclideanSpace.single 0 1) + Lw (EuclideanSpace.single 1 1) := by
  rw [physDiv_def, dxScalar_eq_of_hasFDerivAt hu, dzScalar_eq_of_hasFDerivAt hw]

@[simp] lemma physLaplacian_const (c : ℝ) (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    physLaplacian (fun _ _ ↦ c) t y = 0 := by simp [physLaplacian_def]

@[simp] lemma physLaplacian_neg (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    physLaplacian (fun τ z ↦ -f τ z) t y = -physLaplacian f t y := by
  simp [physLaplacian_def]; ring

lemma physLaplacian_smul (c : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    physLaplacian (fun τ z ↦ c • f τ z) t y = c • physLaplacian f t y := by
  simp [physLaplacian_def, smul_eq_mul]; ring

@[simp] lemma physLaplacian_const_mul (c : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    physLaplacian (fun τ z ↦ c * f τ z) t y = c * physLaplacian f t y :=
  physLaplacian_smul c f t y

/-- Additivity of `physLaplacian` for `C²` fields at `(t, y)`. -/
theorem physLaplacian_add {f g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiffAt ℝ 2 (f t) y) (hg : ContDiffAt ℝ 2 (g t) y) :
    physLaplacian (fun τ z ↦ f τ z + g τ z) t y =
      physLaplacian f t y + physLaplacian g t y := by
  simp only [physLaplacian_def, dxxScalar_add hf hg, dzzScalar_add hf hg]; ring

/-- Subtraction linearity of `physLaplacian` for `C²` fields at `(t, y)`. -/
theorem physLaplacian_sub {f g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiffAt ℝ 2 (f t) y) (hg : ContDiffAt ℝ 2 (g t) y) :
    physLaplacian (fun τ z ↦ f τ z - g τ z) t y =
      physLaplacian f t y - physLaplacian g t y := by
  simp only [physLaplacian_def, dxxScalar_sub hf hg, dzzScalar_sub hf hg]; ring

@[simp] lemma physConvective_zero_left (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    physConvective (fun _ _ ↦ 0) (fun _ _ ↦ 0) f t y = 0 := by simp [physConvective_def]

@[simp] lemma physConvective_const_right (u w : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (c : ℝ) (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    physConvective u w (fun _ _ ↦ c) t y = 0 := by simp [physConvective_def]

@[simp] lemma physConvective_neg_right (u w f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    physConvective u w (fun τ z ↦ -f τ z) t y = -physConvective u w f t y := by
  simp [physConvective_def]; ring

lemma physConvective_smul_right (c : ℝ) (u w f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    physConvective u w (fun τ z ↦ c • f τ z) t y = c • physConvective u w f t y := by
  simp [physConvective_def, smul_eq_mul]; ring

@[simp] lemma physConvective_const_mul_right (c : ℝ) (u w f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    physConvective u w (fun τ z ↦ c * f τ z) t y = c * physConvective u w f t y :=
  physConvective_smul_right c u w f t y

/-- Additivity of `physConvective` in the advected scalar field at `(t, y)`. -/
theorem physConvective_add_right {u w f g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ (f t) y) (hg : DifferentiableAt ℝ (g t) y) :
    physConvective u w (fun τ z ↦ f τ z + g τ z) t y =
      physConvective u w f t y + physConvective u w g t y := by
  simp only [physConvective_def, dxScalar_add hf hg, dzScalar_add hf hg]; ring

/-- Subtraction linearity of `physConvective` in the advected scalar field at `(t, y)`. -/
theorem physConvective_sub_right {u w f g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ (f t) y) (hg : DifferentiableAt ℝ (g t) y) :
    physConvective u w (fun τ z ↦ f τ z - g τ z) t y =
      physConvective u w f t y - physConvective u w g t y := by
  simp only [physConvective_def, dxScalar_sub hf hg, dzScalar_sub hf hg]; ring

end DifferentialOperators

/-! ### Fluid Domain, Free Surface, Bathymetry, and Water Depth -/

section DomainGeometry

/-- Time-dependent 2D physical fluid domain
$\Omega(t) = \{(x, z) \in \mathbb{R}^2 \mid x_1 \le x \le x_2,\ -h(x) \le z \le \eta(t, x)\}$. -/
@[expose] def fluidDomain2D (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (x₁ x₂ t : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | y 0 ∈ Set.Icc x₁ x₂ ∧ -h (y 0) ≤ y 1 ∧ y 1 ≤ η t (y 0)}

lemma fluidDomain2D_def (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (x₁ x₂ t : ℝ) :
    fluidDomain2D h η x₁ x₂ t =
      {y | y 0 ∈ Set.Icc x₁ x₂ ∧ -h (y 0) ≤ y 1 ∧ y 1 ≤ η t (y 0)} := by rfl

@[simp, grind =]
lemma mem_fluidDomain2D_iff {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ} {x₁ x₂ t : ℝ}
    {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ fluidDomain2D h η x₁ x₂ t ↔
      y 0 ∈ Set.Icc x₁ x₂ ∧ -h (y 0) ≤ y 1 ∧ y 1 ≤ η t (y 0) := Iff.rfl

@[grind =]
lemma toPhys2D_mem_fluidDomain2D_iff {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ} {x₁ x₂ t x z : ℝ} :
    toPhys2D x z ∈ fluidDomain2D h η x₁ x₂ t ↔
      x ∈ Set.Icc x₁ x₂ ∧ -h x ≤ z ∧ z ≤ η t x := by simp [mem_fluidDomain2D_iff]

/-- Free-surface boundary graph
$\Gamma_{FS}(t) = \{(x, \eta(t, x)) \mid x_1 \le x \le x_2\}$. -/
@[expose] def freeSurfaceGraph (η : ℝ → ℝ → ℝ) (x₁ x₂ t : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | y 0 ∈ Set.Icc x₁ x₂ ∧ y 1 = η t (y 0)}

lemma freeSurfaceGraph_def (η : ℝ → ℝ → ℝ) (x₁ x₂ t : ℝ) :
    freeSurfaceGraph η x₁ x₂ t = {y | y 0 ∈ Set.Icc x₁ x₂ ∧ y 1 = η t (y 0)} := by rfl

@[simp, grind =]
lemma mem_freeSurfaceGraph_iff {η : ℝ → ℝ → ℝ} {x₁ x₂ t : ℝ} {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ freeSurfaceGraph η x₁ x₂ t ↔ y 0 ∈ Set.Icc x₁ x₂ ∧ y 1 = η t (y 0) := Iff.rfl

/-- Bathymetry bottom boundary graph
$\Gamma_b = \{(x, -h(x)) \mid x_1 \le x \le x_2\}$. -/
@[expose] def bathymetryGraph (h : ℝ → ℝ) (x₁ x₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | y 0 ∈ Set.Icc x₁ x₂ ∧ y 1 = -h (y 0)}

lemma bathymetryGraph_def (h : ℝ → ℝ) (x₁ x₂ : ℝ) :
    bathymetryGraph h x₁ x₂ = {y | y 0 ∈ Set.Icc x₁ x₂ ∧ y 1 = -h (y 0)} := by rfl

@[simp, grind =]
lemma mem_bathymetryGraph_iff {h : ℝ → ℝ} {x₁ x₂ : ℝ} {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ bathymetryGraph h x₁ x₂ ↔ y 0 ∈ Set.Icc x₁ x₂ ∧ y 1 = -h (y 0) := Iff.rfl

/-- Total water column depth $d(t, x) = \eta(t, x) + h(x)$. -/
@[expose] def waterDepth (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := η t x + h x

lemma waterDepth_def (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (t x : ℝ) :
    waterDepth h η t x = η t x + h x := by rfl

/-- When the total water depth is non-negative across `[x₁, x₂]`, the free-surface graph lies in
the closed fluid domain `fluidDomain2D`. -/
theorem freeSurfaceGraph_subset_fluidDomain2D {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ} {x₁ x₂ t : ℝ}
    (hdepth : ∀ x ∈ Set.Icc x₁ x₂, 0 ≤ waterDepth h η t x) :
    freeSurfaceGraph η x₁ x₂ t ⊆ fluidDomain2D h η x₁ x₂ t := by
  intro y hy; rw [mem_freeSurfaceGraph_iff] at hy; rw [mem_fluidDomain2D_iff]
  refine ⟨hy.1, ?_, hy.2.le⟩
  have hd := hdepth (y 0) hy.1; rw [waterDepth_def] at hd; linarith [hy.2]

/-- When the total water depth is non-negative across `[x₁, x₂]`, the bathymetry graph lies in the
closed fluid domain `fluidDomain2D`. -/
theorem bathymetryGraph_subset_fluidDomain2D {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ} {x₁ x₂ t : ℝ}
    (hdepth : ∀ x ∈ Set.Icc x₁ x₂, 0 ≤ waterDepth h η t x) :
    bathymetryGraph h x₁ x₂ ⊆ fluidDomain2D h η x₁ x₂ t := by
  intro y hy; rw [mem_bathymetryGraph_iff] at hy; rw [mem_fluidDomain2D_iff]
  refine ⟨hy.1, hy.2.symm.le, ?_⟩
  have hd := hdepth (y 0) hy.1; rw [waterDepth_def] at hd; linarith [hy.2]

end DomainGeometry

/-! ### Governing Equations and Boundary Condition Predicates -/

section GoverningEquations

/-- Divergence-free mass conservation $\nabla \cdot \mathbf{u} = 0$ on $\Omega(t)$ for all
$t \in T$. -/
@[expose] def IsIncompressible2D (T : Set ℝ) (Ω : ℝ → Set (EuclideanSpace ℝ (Fin 2)))
    (u w : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∀ t ∈ T, ∀ y ∈ Ω t, physDiv u w t y = 0

lemma isIncompressible2D_iff (T : Set ℝ) (Ω : ℝ → Set (EuclideanSpace ℝ (Fin 2)))
    (u w : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsIncompressible2D T Ω u w ↔ ∀ t ∈ T, ∀ y ∈ Ω t, physDiv u w t y = 0 :=
  Iff.rfl

/-- Two-dimensional incompressible Navier-Stokes momentum equations with constant density
$\rho \neq 0$, gravitational acceleration $\mathbf{g} = (0, -g_z)$, and kinematic viscosity $\nu$
on $\Omega(t)$ for all $t \in T$. -/
@[expose] def IsMomentumINSE2D (T : Set ℝ) (Ω : ℝ → Set (EuclideanSpace ℝ (Fin 2)))
    (ρ g_z ν : ℝ) (u w p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ρ ≠ 0 ∧ ∀ t ∈ T, ∀ y ∈ Ω t,
    dtScalar u t y =
      -(1 / ρ) * dxScalar p t y + ν * physLaplacian u t y - physConvective u w u t y ∧
    dtScalar w t y =
      -(1 / ρ) * dzScalar p t y - g_z + ν * physLaplacian w t y - physConvective u w w t y

lemma isMomentumINSE2D_iff (T : Set ℝ) (Ω : ℝ → Set (EuclideanSpace ℝ (Fin 2)))
    (ρ g_z ν : ℝ) (u w p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsMomentumINSE2D T Ω ρ g_z ν u w p ↔
      ρ ≠ 0 ∧ ∀ t ∈ T, ∀ y ∈ Ω t,
        dtScalar u t y =
          -(1 / ρ) * dxScalar p t y + ν * physLaplacian u t y - physConvective u w u t y ∧
        dtScalar w t y =
          -(1 / ρ) * dzScalar p t y - g_z + ν * physLaplacian w t y - physConvective u w w t y :=
  Iff.rfl

/-- Kinematic free-surface boundary condition
$\partial_t \eta + \tilde{u}\,\partial_x \eta = \tilde{w}$ at $z = \eta(t, x)$ for $t \in T$ and
$x \in [x_1, x_2]$. -/
@[expose] def HasKinematicFreeSurfaceBC (T : Set ℝ) (x₁ x₂ : ℝ)
    (η : ℝ → ℝ → ℝ) (u w : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∀ t ∈ T, ∀ x ∈ Set.Icc x₁ x₂,
    deriv (fun τ ↦ η τ x) t + u t (toPhys2D x (η t x)) * deriv (η t) x =
      w t (toPhys2D x (η t x))

lemma hasKinematicFreeSurfaceBC_iff (T : Set ℝ) (x₁ x₂ : ℝ)
    (η : ℝ → ℝ → ℝ) (u w : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    HasKinematicFreeSurfaceBC T x₁ x₂ η u w ↔
      ∀ t ∈ T, ∀ x ∈ Set.Icc x₁ x₂,
        deriv (fun τ ↦ η τ x) t + u t (toPhys2D x (η t x)) * deriv (η t) x =
          w t (toPhys2D x (η t x)) :=
  Iff.rfl

/-- Impermeability slip boundary condition $\mathbf{n} \cdot \mathbf{u} = 0$ on a spatial boundary
$\Gamma$ for all $t \in T$. -/
@[expose] def HasNormalSlipBC (T : Set ℝ) (Γ : Set (EuclideanSpace ℝ (Fin 2)))
    (n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (u w : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∀ t ∈ T, ∀ y ∈ Γ, n y 0 * u t y + n y 1 * w t y = 0

lemma hasNormalSlipBC_iff (T : Set ℝ) (Γ : Set (EuclideanSpace ℝ (Fin 2)))
    (n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (u w : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    HasNormalSlipBC T Γ n u w ↔ ∀ t ∈ T, ∀ y ∈ Γ, n y 0 * u t y + n y 1 * w t y = 0 :=
  Iff.rfl

/-- Impermeability slip condition along the bathymetry $z = -h(x)$ using the normal direction
$(h'(x), 1)$ for $t \in T$ and $x \in [x_1, x_2]$. -/
@[expose] def HasBathymetrySlipBC (T : Set ℝ) (x₁ x₂ : ℝ) (h : ℝ → ℝ)
    (u w : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∀ t ∈ T, ∀ x ∈ Set.Icc x₁ x₂,
    deriv h x * u t (toPhys2D x (-h x)) + w t (toPhys2D x (-h x)) = 0

lemma hasBathymetrySlipBC_iff (T : Set ℝ) (x₁ x₂ : ℝ) (h : ℝ → ℝ)
    (u w : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    HasBathymetrySlipBC T x₁ x₂ h u w ↔
      ∀ t ∈ T, ∀ x ∈ Set.Icc x₁ x₂,
        deriv h x * u t (toPhys2D x (-h x)) + w t (toPhys2D x (-h x)) = 0 :=
  Iff.rfl

/-- Equivalence between `HasBathymetrySlipBC` and `HasNormalSlipBC` on `bathymetryGraph` with
unnormalized normal `(h'(y₀), 1)`. -/
theorem hasBathymetrySlipBC_iff_hasNormalSlipBC (T : Set ℝ) (x₁ x₂ : ℝ) (h : ℝ → ℝ)
    (u w : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    HasBathymetrySlipBC T x₁ x₂ h u w ↔
      HasNormalSlipBC T (bathymetryGraph h x₁ x₂)
        (fun y ↦ toPhys2D (deriv h (y 0)) 1) u w := by
  constructor
  · intro hbc t ht y hy
    rw [mem_bathymetryGraph_iff] at hy
    have hy_eq : y = toPhys2D (y 0) (-h (y 0)) := by
      rw [← hy.2, toPhys2D_eta]
    rw [hy_eq]
    simpa [toPhys2D_zero, toPhys2D_one] using hbc t ht (y 0) hy.1
  · intro hbc t ht x hx
    have hmem : toPhys2D x (-h x) ∈ bathymetryGraph h x₁ x₂ := by
      simp [mem_bathymetryGraph_iff, hx]
    simpa [toPhys2D_zero, toPhys2D_one] using hbc t ht (toPhys2D x (-h x)) hmem

/-- Reference pressure condition $p = 0$ on the free surface $z = \eta(t, x)$ for all $t \in T$ and
$x \in [x_1, x_2]$. -/
@[expose] def HasFreeSurfacePressureBC (T : Set ℝ) (x₁ x₂ : ℝ) (η : ℝ → ℝ → ℝ)
    (p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∀ t ∈ T, ∀ x ∈ Set.Icc x₁ x₂, p t (toPhys2D x (η t x)) = 0

lemma hasFreeSurfacePressureBC_iff (T : Set ℝ) (x₁ x₂ : ℝ) (η : ℝ → ℝ → ℝ)
    (p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    HasFreeSurfacePressureBC T x₁ x₂ η p ↔
      ∀ t ∈ T, ∀ x ∈ Set.Icc x₁ x₂, p t (toPhys2D x (η t x)) = 0 :=
  Iff.rfl

/-- Graph-membership characterization of `HasFreeSurfacePressureBC`. -/
theorem hasFreeSurfacePressureBC_iff_on_graph (T : Set ℝ) (x₁ x₂ : ℝ) (η : ℝ → ℝ → ℝ)
    (p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    HasFreeSurfacePressureBC T x₁ x₂ η p ↔
      ∀ t ∈ T, ∀ y ∈ freeSurfaceGraph η x₁ x₂ t, p t y = 0 := by
  constructor
  · intro hp t ht y hy
    rw [mem_freeSurfaceGraph_iff] at hy
    have hy_eq : y = toPhys2D (y 0) (η t (y 0)) := by
      rw [← hy.2, toPhys2D_eta]
    rw [hy_eq]
    exact hp t ht (y 0) hy.1
  · intro hp t ht x hx
    exact hp t ht (toPhys2D x (η t x)) (by simp [mem_freeSurfaceGraph_iff, hx])

/-- Coupled free-surface incompressible Navier-Stokes system on `fluidDomain2D h η x₁ x₂` over
time set `T`: positive fluid density `0 < ρ`, strictly positive water depth across `[x₁, x₂]`,
incompressibility, momentum equations with gravity `(0, -g_z)`, kinematic free-surface condition,
bathymetry slip condition, and zero free-surface reference pressure. -/
@[expose] def IsFreeSurfaceINSE2D (T : Set ℝ) (x₁ x₂ ρ g_z ν : ℝ) (h : ℝ → ℝ)
    (η : ℝ → ℝ → ℝ) (u w p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  0 < ρ ∧
    (∀ t ∈ T, ∀ x ∈ Set.Icc x₁ x₂, 0 < waterDepth h η t x) ∧
    IsIncompressible2D T (fluidDomain2D h η x₁ x₂) u w ∧
    IsMomentumINSE2D T (fluidDomain2D h η x₁ x₂) ρ g_z ν u w p ∧
    HasKinematicFreeSurfaceBC T x₁ x₂ η u w ∧
    HasBathymetrySlipBC T x₁ x₂ h u w ∧
    HasFreeSurfacePressureBC T x₁ x₂ η p

lemma isFreeSurfaceINSE2D_iff (T : Set ℝ) (x₁ x₂ ρ g_z ν : ℝ) (h : ℝ → ℝ)
    (η : ℝ → ℝ → ℝ) (u w p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsFreeSurfaceINSE2D T x₁ x₂ ρ g_z ν h η u w p ↔
      0 < ρ ∧
        (∀ t ∈ T, ∀ x ∈ Set.Icc x₁ x₂, 0 < waterDepth h η t x) ∧
        IsIncompressible2D T (fluidDomain2D h η x₁ x₂) u w ∧
        IsMomentumINSE2D T (fluidDomain2D h η x₁ x₂) ρ g_z ν u w p ∧
        HasKinematicFreeSurfaceBC T x₁ x₂ η u w ∧
        HasBathymetrySlipBC T x₁ x₂ h u w ∧
        HasFreeSurfacePressureBC T x₁ x₂ η p :=
  Iff.rfl

end GoverningEquations

/-! ### Hydrostatic-Dynamic Pressure Splitting -/

section PressureSplitting

/-- Hydrostatic pressure contribution $p_S(t, x, z) = \rho g_z (\eta(t, x) - z)$. -/
@[expose] def hydrostaticPressure (ρ g_z : ℝ) (η : ℝ → ℝ → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : ℝ := ρ * g_z * (η t (y 0) - y 1)

lemma hydrostaticPressure_def (ρ g_z : ℝ) (η : ℝ → ℝ → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    hydrostaticPressure ρ g_z η t y = ρ * g_z * (η t (y 0) - y 1) := by rfl

@[simp, grind =]
lemma hydrostaticPressure_apply (ρ g_z : ℝ) (η : ℝ → ℝ → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    hydrostaticPressure ρ g_z η t y = ρ * g_z * (η t (y 0) - y 1) := by rfl

/-- Dynamic pressure $p_D(t, y) = p(t, y) - p_S(t, y)$. -/
@[expose] def dynamicPressure (p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (ρ g_z : ℝ) (η : ℝ → ℝ → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : ℝ := p t y - hydrostaticPressure ρ g_z η t y

lemma dynamicPressure_def (p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (ρ g_z : ℝ) (η : ℝ → ℝ → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    dynamicPressure p ρ g_z η t y = p t y - hydrostaticPressure ρ g_z η t y := by rfl

@[simp, grind =]
lemma dynamicPressure_apply (p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (ρ g_z : ℝ) (η : ℝ → ℝ → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    dynamicPressure p ρ g_z η t y = p t y - hydrostaticPressure ρ g_z η t y := by rfl

/-- Pressure decomposition $p = p_S + p_D$. -/
theorem hydrostaticPressure_add_dynamicPressure
    (p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (ρ g_z : ℝ) (η : ℝ → ℝ → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    hydrostaticPressure ρ g_z η t y + dynamicPressure p ρ g_z η t y = p t y := by
  simp only [hydrostaticPressure_apply, dynamicPressure_apply]; ring

/-- Hydrostatic pressure vanishes identically on the free surface $z = \eta(t, x)$. -/
theorem hydrostaticPressure_freeSurface_eq_zero (ρ g_z : ℝ) (η : ℝ → ℝ → ℝ) (t x : ℝ) :
    hydrostaticPressure ρ g_z η t (toPhys2D x (η t x)) = 0 := by
  simp [hydrostaticPressure_apply]

/-- Dynamic pressure vanishes on the free surface $z = \eta(t, x)$ if and only if the total
pressure vanishes there. -/
theorem dynamicPressure_freeSurface_eq_zero_iff
    (p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (ρ g_z : ℝ) (η : ℝ → ℝ → ℝ) (t x : ℝ) :
    dynamicPressure p ρ g_z η t (toPhys2D x (η t x)) = 0 ↔
      p t (toPhys2D x (η t x)) = 0 := by simp [dynamicPressure_apply]

/-- Free-surface pressure boundary condition equivalence between total pressure and dynamic
pressure. -/
theorem hasFreeSurfacePressureBC_dynamicPressure_iff
    (T : Set ℝ) (x₁ x₂ ρ g_z : ℝ) (η : ℝ → ℝ → ℝ)
    (p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    HasFreeSurfacePressureBC T x₁ x₂ η (dynamicPressure p ρ g_z η) ↔
      HasFreeSurfacePressureBC T x₁ x₂ η p := by
  simp only [hasFreeSurfacePressureBC_iff, dynamicPressure_freeSurface_eq_zero_iff]

private lemma hasFDerivAt_hydrostaticPressure
    {ρ g_z : ℝ} {η : ℝ → ℝ → ℝ} {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hη : DifferentiableAt ℝ (η t) (y 0)) :
    HasFDerivAt (hydrostaticPressure ρ g_z η t)
      ((ρ * g_z) • (deriv (η t) (y 0) • coordProj 0 - coordProj 1)) y := by
  have h0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ η t (z 0))
      (deriv (η t) (y 0) • coordProj 0) y := by
    have hcomp := hη.hasDerivAt.hasFDerivAt.comp y (coordProj 0).hasFDerivAt
    refine hcomp.congr_fderiv ?_
    ext v; simp [coordProj, mul_comm]
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) (coordProj 1) y :=
    (coordProj 1).hasFDerivAt
  have hsub := (h0.sub h1).const_smul (ρ * g_z)
  convert hsub using 1
  ext z; simp [hydrostaticPressure_apply, smul_eq_mul, mul_sub]

private lemma differentiableAt_hydrostaticPressure
    {ρ g_z : ℝ} {η : ℝ → ℝ → ℝ} {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hη : DifferentiableAt ℝ (η t) (y 0)) :
    DifferentiableAt ℝ (hydrostaticPressure ρ g_z η t) y :=
  (hasFDerivAt_hydrostaticPressure hη).differentiableAt

/-- Horizontal partial derivative of hydrostatic pressure:
$\partial_x p_S(t, y) = \rho g_z \partial_x \eta(t, y_0)$. -/
theorem dxScalar_hydrostaticPressure
    {ρ g_z : ℝ} {η : ℝ → ℝ → ℝ} {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hη : DifferentiableAt ℝ (η t) (y 0)) :
    dxScalar (hydrostaticPressure ρ g_z η) t y = ρ * g_z * deriv (η t) (y 0) := by
  rw [dxScalar_eq_of_hasFDerivAt (hasFDerivAt_hydrostaticPressure hη)]
  simp [coordProj, smul_eq_mul]

/-- Vertical partial derivative of hydrostatic pressure:
$\partial_z p_S(t, y) = -\rho g_z$. -/
theorem dzScalar_hydrostaticPressure
    {ρ g_z : ℝ} {η : ℝ → ℝ → ℝ} {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hη : DifferentiableAt ℝ (η t) (y 0)) :
    dzScalar (hydrostaticPressure ρ g_z η) t y = -(ρ * g_z) := by
  rw [dzScalar_eq_of_hasFDerivAt (hasFDerivAt_hydrostaticPressure hη)]
  simp [coordProj, smul_eq_mul]

/-- Exact hydrostatic vertical balance: $-\frac{1}{\rho}\partial_z p_S - g_z = 0$ when
$\rho \neq 0$ and $\eta(t, \cdot)$ is differentiable at $y_0$. -/
theorem neg_inv_rho_dzScalar_hydrostaticPressure_sub_gravity
    {ρ g_z : ℝ} (hρ : ρ ≠ 0) {η : ℝ → ℝ → ℝ} {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hη : DifferentiableAt ℝ (η t) (y 0)) :
    -(1 / ρ) * dzScalar (hydrostaticPressure ρ g_z η) t y - g_z = 0 := by
  rw [dzScalar_hydrostaticPressure hη]; field_simp [hρ]; ring

/-- Equivalence between the momentum equations in total pressure $p$ and in dynamic pressure
$p_D = p - p_S$, where the vertical hydrostatic pressure gradient cancels the gravity term $-g_z$
and the horizontal hydrostatic pressure gradient contributes $-g_z \partial_x \eta$. -/
theorem isMomentumINSE2D_dynamicPressure_iff
    {T : Set ℝ} {Ω : ℝ → Set (EuclideanSpace ℝ (Fin 2))}
    {ρ g_z ν : ℝ} (hρ : ρ ≠ 0)
    {η : ℝ → ℝ → ℝ} {u w p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hη : ∀ t ∈ T, ∀ y ∈ Ω t, DifferentiableAt ℝ (η t) (y 0))
    (hp : ∀ t ∈ T, ∀ y ∈ Ω t, DifferentiableAt ℝ (p t) y) :
    IsMomentumINSE2D T Ω ρ g_z ν u w p ↔
      ∀ t ∈ T, ∀ y ∈ Ω t,
        dtScalar u t y =
          -(1 / ρ) * dxScalar (dynamicPressure p ρ g_z η) t y - g_z * deriv (η t) (y 0) +
            ν * physLaplacian u t y - physConvective u w u t y ∧
        dtScalar w t y =
          -(1 / ρ) * dzScalar (dynamicPressure p ρ g_z η) t y +
            ν * physLaplacian w t y - physConvective u w w t y := by
  have hp_split : ∀ t ∈ T, ∀ y ∈ Ω t,
      dxScalar p t y =
        dxScalar (dynamicPressure p ρ g_z η) t y + ρ * g_z * deriv (η t) (y 0) ∧
      dzScalar p t y = dzScalar (dynamicPressure p ρ g_z η) t y - ρ * g_z := by
    intro t ht y hy
    have hps_diff := differentiableAt_hydrostaticPressure (ρ := ρ) (g_z := g_z) (hη t ht y hy)
    have hpD_diff : DifferentiableAt ℝ (dynamicPressure p ρ g_z η t) y :=
      (hp t ht y hy).sub hps_diff
    have heq_fn : (fun z ↦ hydrostaticPressure ρ g_z η t z + dynamicPressure p ρ g_z η t z) =
        p t := funext fun z ↦ hydrostaticPressure_add_dynamicPressure p ρ g_z η t z
    have hdx : dxScalar p t y =
        dxScalar (hydrostaticPressure ρ g_z η) t y +
          dxScalar (dynamicPressure p ρ g_z η) t y := by
      have hadd := dxScalar_add (f := hydrostaticPressure ρ g_z η)
        (g := dynamicPressure p ρ g_z η) hps_diff hpD_diff
      rwa [dxScalar_def, heq_fn, ← dxScalar_def] at hadd
    have hdz : dzScalar p t y =
        dzScalar (hydrostaticPressure ρ g_z η) t y +
          dzScalar (dynamicPressure p ρ g_z η) t y := by
      have hadd := dzScalar_add (f := hydrostaticPressure ρ g_z η)
        (g := dynamicPressure p ρ g_z η) hps_diff hpD_diff
      rwa [dzScalar_def, heq_fn, ← dzScalar_def] at hadd
    rw [dxScalar_hydrostaticPressure (hη t ht y hy)] at hdx
    rw [dzScalar_hydrostaticPressure (hη t ht y hy)] at hdz
    exact ⟨by linarith, by linarith⟩
  rw [isMomentumINSE2D_iff]
  constructor
  · rintro ⟨_, hmom⟩ t ht y hy
    obtain ⟨hmom_u, hmom_w⟩ := hmom t ht y hy
    obtain ⟨hdx, hdz⟩ := hp_split t ht y hy
    exact ⟨by rw [hmom_u, hdx]; field_simp [hρ]; ring,
      by rw [hmom_w, hdz]; field_simp [hρ]; ring⟩
  · intro hdyn
    refine ⟨hρ, fun t ht y hy ↦ ?_⟩
    obtain ⟨hdyn_u, hdyn_w⟩ := hdyn t ht y hy
    obtain ⟨hdx, hdz⟩ := hp_split t ht y hy
    exact ⟨by rw [hdyn_u, hdx]; field_simp [hρ]; ring,
      by rw [hdyn_w, hdz]; field_simp [hρ]; ring⟩

end PressureSplitting

/-! ### Non-Degenerate Intended-Domain Witnesses -/

section Witnesses

/-- **Witness 1 (Stationary hydrostatic fluid over curved bathymetry)**: with $h(x) = 2 + \cos x$,
$\eta(t, x) = 0$, zero velocity $(u, w) = (0, 0)$, and hydrostatic pressure
$p = p_S(999.70, 9.81, \eta)$ on $[0, 2\pi] \times [0, 1]$, the water depth is strictly positive,
the bathymetry is curved ($h(0) \neq h(\pi)$), the domain is nonempty, lateral wall slip holds, and
the full free-surface INSE system `IsFreeSurfaceINSE2D` is satisfied. -/
theorem witness_hydrostatic_curvedBathymetry :
    let T : Set ℝ := Set.Icc 0 1
    let h : ℝ → ℝ := fun x ↦ 2 + Real.cos x
    let η : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let u : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 0
    let w : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 0
    let p := hydrostaticPressure 999.70 9.81 η
    (∀ t ∈ T, ∀ x ∈ Set.Icc 0 (2 * Real.pi), 0 < waterDepth h η t x) ∧
      h 0 ≠ h Real.pi ∧
      toPhys2D Real.pi (-1 / 2) ∈ fluidDomain2D h η 0 (2 * Real.pi) 0 ∧
      HasNormalSlipBC T {y | y 0 = 0 ∨ y 0 = 2 * Real.pi} (fun _ ↦ toPhys2D 1 0) u w ∧
      IsFreeSurfaceINSE2D T 0 (2 * Real.pi) 999.70 9.81 1e-6 h η u w p := by
  intro T h η u w p
  have hdepth : ∀ t ∈ T, ∀ x ∈ Set.Icc 0 (2 * Real.pi), 0 < waterDepth h η t x := fun _ _ x _ ↦ by
    rw [waterDepth_def]; linarith [Real.neg_one_le_cos x]
  have hcurved : h 0 ≠ h Real.pi := by simp [h]; norm_num
  have hmem : toPhys2D Real.pi (-1 / 2) ∈ fluidDomain2D h η 0 (2 * Real.pi) 0 := by
    rw [toPhys2D_mem_fluidDomain2D_iff]
    refine ⟨⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩, ?_, by norm_num⟩
    simp [h]; norm_num
  have hwall : HasNormalSlipBC T {y | y 0 = 0 ∨ y 0 = 2 * Real.pi} (fun _ ↦ toPhys2D 1 0) u w :=
    fun _ _ _ _ ↦ by simp [u, w]
  have hinc : IsIncompressible2D T (fluidDomain2D h η 0 (2 * Real.pi)) u w := fun t _ y _ ↦ by
    simp [u, w]
  have hmom : IsMomentumINSE2D T (fluidDomain2D h η 0 (2 * Real.pi)) 999.70 9.81 1e-6 u w p := by
    refine ⟨by norm_num, fun t _ y _ ↦ ?_⟩
    have hη_diff : DifferentiableAt ℝ (η t) (y 0) := differentiableAt_const (0 : ℝ)
    have hdx_p : dxScalar p t y = 0 := by simp [p, dxScalar_hydrostaticPressure hη_diff, η]
    have hdz_p : dzScalar p t y = -(999.70 * 9.81) := dzScalar_hydrostaticPressure hη_diff
    constructor
    · simp [u, w, hdx_p]
    · dsimp only [w]; rw [dtScalar_const, hdz_p, physLaplacian_const, physConvective_const_right]
      norm_num
  have hkin : HasKinematicFreeSurfaceBC T 0 (2 * Real.pi) η u w := fun _ _ _ _ ↦ by simp [η, u, w]
  have hbath : HasBathymetrySlipBC T 0 (2 * Real.pi) h u w := fun _ _ _ _ ↦ by simp [u, w]
  have hpbc : HasFreeSurfacePressureBC T 0 (2 * Real.pi) η p := fun t _ x _ ↦
    hydrostaticPressure_freeSurface_eq_zero 999.70 9.81 η t x
  exact ⟨hdepth, hcurved, hmem, hwall, ⟨by norm_num, hdepth, hinc, hmom, hkin, hbath, hpbc⟩⟩

/-- **Parametric viscous steady shear free-surface flow**: for any positive density `ρ > 0`,
shear rate `U₀`, gravity `g_z`, viscosity `ν`, horizontal span `[x₁, x₂]`, and time set `T`, the
linear shear velocity `u(t, y) = U₀ * (y 1 + 1)`, `w = 0` over flat bed `h(x) = 1` with flat
surface `η = 0` and hydrostatic pressure satisfies `IsFreeSurfaceINSE2D`. -/
theorem shearFlow_isFreeSurfaceINSE2D (T : Set ℝ) (x₁ x₂ U₀ ρ g_z ν : ℝ) (hρ : 0 < ρ) :
    let h : ℝ → ℝ := fun _ ↦ 1
    let η : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let u : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ y ↦ U₀ * (y 1 + 1)
    let w : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 0
    let p := hydrostaticPressure ρ g_z η
    IsFreeSurfaceINSE2D T x₁ x₂ ρ g_z ν h η u w p := by
  intro h η u w p
  have hdepth : ∀ t ∈ T, ∀ x ∈ Set.Icc x₁ x₂, 0 < waterDepth h η t x := fun _ _ _ _ ↦ by
    simp [waterDepth_def, h, η]
  have hdx_u : ∀ t y, dxScalar u t y = 0 := fun t y ↦ by
    simpa [u] using dxScalar_comp_coord1 (fun _ z ↦ U₀ * (z + 1)) t y
  have hdz_u : ∀ t y, dzScalar u t y = U₀ := fun t y ↦ by
    have hg : HasDerivAt (fun z : ℝ ↦ U₀ * (z + 1)) U₀ (y 1) := by
      simpa using ((hasDerivAt_id (y 1)).add_const (1 : ℝ)).const_mul U₀
    simpa [u] using dzScalar_comp_coord1 (g := fun _ z ↦ U₀ * (z + 1)) hg
  have hlap_u : ∀ t y, physLaplacian u t y = 0 := fun t y ↦ by
    have hdxx : dxxScalar u t y = 0 := by
      rw [dxxScalar_def]; change dxScalar (fun τ z ↦ dxScalar u τ z) t y = 0
      simp_rw [hdx_u]; exact dxScalar_const 0 t y
    have hdzz : dzzScalar u t y = 0 := by
      rw [dzzScalar_def]; change dzScalar (fun τ z ↦ dzScalar u τ z) t y = 0
      simp_rw [hdz_u]; exact dzScalar_const U₀ t y
    rw [physLaplacian_def, hdxx, hdzz, add_zero]
  have hinc : IsIncompressible2D T (fluidDomain2D h η x₁ x₂) u w := fun t _ y _ ↦ by
    rw [physDiv_def, hdx_u t y]; simp [w]
  have hmom : IsMomentumINSE2D T (fluidDomain2D h η x₁ x₂) ρ g_z ν u w p := by
    refine ⟨hρ.ne', fun t _ y _ ↦ ?_⟩
    have hη_diff : DifferentiableAt ℝ (η t) (y 0) := differentiableAt_const (0 : ℝ)
    have hdx_p : dxScalar p t y = 0 := by simp [p, dxScalar_hydrostaticPressure hη_diff, η]
    have hdz_p : dzScalar p t y = -(ρ * g_z) := dzScalar_hydrostaticPressure hη_diff
    have hconv_u : physConvective u w u t y = 0 := by
      rw [physConvective_def, hdx_u t y]; simp [w]
    constructor
    · rw [dtScalar_const_time, hdx_p, hlap_u t y, hconv_u]; ring
    · dsimp only [w]; rw [dtScalar_const, hdz_p, physLaplacian_const, physConvective_const_right]
      field_simp [hρ.ne']; ring
  have hkin : HasKinematicFreeSurfaceBC T x₁ x₂ η u w := fun _ _ _ _ ↦ by simp [η, w]
  have hbath : HasBathymetrySlipBC T x₁ x₂ h u w := fun _ _ _ _ ↦ by simp [h, w]
  have hpbc : HasFreeSurfacePressureBC T x₁ x₂ η p := fun t _ x _ ↦
    hydrostaticPressure_freeSurface_eq_zero ρ g_z η t x
  exact ⟨hρ, hdepth, hinc, hmom, hkin, hbath, hpbc⟩

/-- **Witness 2 (Viscous steady shear free-surface flow)**: concrete non-trivial realization with
`U₀ = 1 ≠ 0`, `ν = 1e-6 > 0`, `ρ = 999.70`, `g_z = 9.81` on `x ∈ [0, 1]`, `t ∈ [0, 1]`,
satisfying `IsFreeSurfaceINSE2D` with non-zero free-surface horizontal velocity and non-zero
vertical shear `∂_z u = 1`. -/
theorem witness_viscous_shear_freeSurfaceINSE2D :
    let T : Set ℝ := Set.Icc 0 1
    let h : ℝ → ℝ := fun _ ↦ 1
    let η : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let u : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ y ↦ 1 * (y 1 + 1)
    let w : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 0
    let p := hydrostaticPressure 999.70 9.81 η
    u 0 (toPhys2D 0 0) ≠ 0 ∧ dzScalar u 0 (toPhys2D 0 0) = 1 ∧
      IsFreeSurfaceINSE2D T 0 1 999.70 9.81 1e-6 h η u w p := by
  intro T h η u w p
  have hdz : dzScalar u 0 (toPhys2D 0 0) = 1 := by
    have hg : HasDerivAt (fun z : ℝ ↦ (1 : ℝ) * (z + 1)) 1 ((toPhys2D 0 0) 1) := by
      simpa using ((hasDerivAt_id ((toPhys2D 0 0) 1)).add_const (1 : ℝ)).const_mul (1 : ℝ)
    simpa [u] using dzScalar_comp_coord1 (g := fun _ z ↦ (1 : ℝ) * (z + 1)) hg
  refine ⟨by simp [u], hdz, ?_⟩
  exact shearFlow_isFreeSurfaceINSE2D T 0 1 1 999.70 9.81 1e-6 (by norm_num)

/-- **Negative Witness**: the horizontally expanding velocity field `u(t, y) = y 0`, `w = 0` has
divergence `∂_x u + ∂_z w = 1 ≠ 0` and therefore violates `IsIncompressible2D` (and hence
`IsFreeSurfaceINSE2D`) on any domain containing at least one spacetime point `(t₀, y₀)`. -/
theorem witness_compressible_violates_isIncompressible2D
    {T : Set ℝ} {Ω : ℝ → Set (EuclideanSpace ℝ (Fin 2))}
    {t₀ : ℝ} {y₀ : EuclideanSpace ℝ (Fin 2)} (ht₀ : t₀ ∈ T) (hy₀ : y₀ ∈ Ω t₀) :
    ¬ IsIncompressible2D T Ω (fun _ y ↦ y 0) (fun _ _ ↦ 0) := by
  intro hinc
  have hdiv := hinc t₀ ht₀ y₀ hy₀
  rw [physDiv_def, dxScalar_coord_x, dzScalar_const] at hdiv
  norm_num at hdiv

end Witnesses

end Papers.arxiv_2411_14977

end
