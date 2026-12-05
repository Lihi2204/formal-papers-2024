module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soonpil Kang, James F. Kelly, Anthony P.
   Austin, Francis X. Giraldo, "Multiscale Modeling Framework using Element-based Galerkin
   Methods for Moist Atmospheric Limited-Area Simulations", arXiv:2407.05927 (v1),
   https://arxiv.org/abs/2407.05927v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.Average

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Governing Equations, Implicit Sponge Layer, and Benchmark States for Moist Atmospheric MMF

Formalizes the continuous governing equations, moist thermodynamics, hydrostatic reference
atmospheres, implicit Rayleigh upper-boundary sponge layer, and 2D squall-line and 3D supercell
benchmark initial perturbations and kinetic-energy diagnostics for the multiscale modeling
framework (MMF) under standard Lean axioms.

## Main declarations

- **Spatial differential operators on `EuclideanSpace ℝ (Fin d)`**:
  `verticalUnitVec`, `verticalCoord`, `spatialDiv`, `spatialDiv_eq_sum`, `convectiveScalar`,
  `convectiveVec`, `convectiveScalar_eq_inner_gradient`, `spatialDiv_smul`,
  `gradient_verticalLift`, `laplacian_const_add_clm_eq_zero`, and `laplacian_const_add_mul_coord`.
- **Moist thermodynamics and hydrostatic reference state**:
  `moistureEpsilon`, `virtualTemperature`, `moistPressure`, `IsHydrostaticBalance`,
  `ReferenceAtmosphere`, `isothermalDensity`, `isothermalPressure`,
  `isothermalReferenceAtmosphere`, and `isHydrostaticBalance_isothermal`.
- **Prognostic state space and nonhydrostatic moist Navier–Stokes equations**:
  `MoistState`, `MicrophysicsTendency`, `microphysicsToMoistState`, `MoistParameters`,
  `buoyancyVec`, `moistTendencyOp`, `IsSpatiallyRegularMoistField`, `IsMoistEvolution`,
  `moistTendencyOp_zero`, `isMoistEvolution_zero`, and `moistTendencyOp_sub_zero_src`.
- **Implicit Rayleigh sponge layer**:
  `rayleighSpongeCoeff`, `spongeDampingVec`, `spongeMoistTendencyOp`,
  `monotoneOn_rayleighSpongeCoeff`, `inner_spongeDampingVec_nonpos`, and
  `spongeMoistTendencyOp_ρPrime`.
- **Benchmark initial states and diagnostics**:
  `spectralGridSize`, `ellipticalRadius`, `thermalBubble`, `supercellMidplaneReflect`,
  `sspRandomPerturbation`, `avgKineticEnergy`, `squallDomain`, `squallInitialState`,
  `supercellDomain`, and `supercellInitialState`.

## Source correspondence

Formalizes compiled sections of `arXiv:2407.05927v1`:

- `sections/Governing_Equations.tex`:
  `\label{sec:governing}`, `\label{eq:governing:rho}` through
  `\label{eq:governing:qr}`, and moist state / hydrostatic balance.
- `sections/SGS.tex` (compiled lines 15–18):
  presence of Kessler microphysical source terms in the SSP versus pure transport in the LSP.
- `sections/Sponge.tex`:
  implicit Rayleigh damping momentum balance and $\sin^2$ damping coefficient (lines 5–13).
- `sections/Numerical_Results.tex`:
  spectral element effective grid spacing $\Delta x = h / N$ (line 4).
- `sections/Squall_Line.tex`:
  `\label{section:squall}`, and averaged KE.
- `sections/Supercell.tex`:
  `\label{eq:supercell:r}`, 3D supercell domain parameters, and mid-$x$-$z$-plane symmetry.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace

namespace Papers.arxiv_2407_05927

/-! ### 1. Spatial Differential Calculus on `EuclideanSpace ℝ (Fin d)` -/

/-- Upward-pointing unit basis vector $\mathbf{k} = e_m$ along `Fin.last m`. -/
def verticalUnitVec (m : ℕ) : EuclideanSpace ℝ (Fin (m + 1)) :=
  EuclideanSpace.single (Fin.last m) 1
theorem verticalUnitVec_def (m : ℕ) : verticalUnitVec m = EuclideanSpace.single (Fin.last m) 1 := by
  rfl
@[simp, grind =] theorem verticalUnitVec_apply_last (m : ℕ) : verticalUnitVec m (Fin.last m) = 1 :=
  by simp [verticalUnitVec]
@[simp, grind =] theorem verticalUnitVec_apply_ne_last {m : ℕ} {i : Fin (m + 1)}
    (hi : i ≠ Fin.last m) : verticalUnitVec m i = 0 := by simp [verticalUnitVec, hi]
theorem verticalUnitVec_apply (m : ℕ) (i : Fin (m + 1)) :
    verticalUnitVec m i = if i = Fin.last m then 1 else 0 := by
  split_ifs with h
  · subst h; exact verticalUnitVec_apply_last m
  · exact verticalUnitVec_apply_ne_last h
@[simp, grind =] theorem norm_verticalUnitVec (m : ℕ) : ‖verticalUnitVec m‖ = 1 := by
  simp [verticalUnitVec]
@[simp, grind =] theorem inner_verticalUnitVec_left {m : ℕ} (u : EuclideanSpace ℝ (Fin (m + 1))) :
    ⟪verticalUnitVec m, u⟫_ℝ = u (Fin.last m) := by
  simp [verticalUnitVec, EuclideanSpace.inner_single_left]
@[simp, grind =] theorem inner_verticalUnitVec_right {m : ℕ} (u : EuclideanSpace ℝ (Fin (m + 1))) :
    ⟪u, verticalUnitVec m⟫_ℝ = u (Fin.last m) := by
  rw [real_inner_comm, inner_verticalUnitVec_left]

/-- Vertical coordinate $z = x_m$ of $x \in \mathbb{R}^{m + 1}$. -/
def verticalCoord {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) : ℝ := x (Fin.last m)
theorem verticalCoord_def {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    verticalCoord x = x (Fin.last m) := by rfl
@[simp, grind =] theorem verticalCoord_apply {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    verticalCoord x = x (Fin.last m) := by rfl

/-- Spatial divergence $\nabla \cdot \mathbf{u}(x) = \mathrm{tr}(D\mathbf{u}(x))$. -/
def spatialDiv {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ u x).toLinearMap
theorem spatialDiv_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialDiv u x =
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ u x).toLinearMap := by rfl

/-- Coordinate expansion $\nabla \cdot \mathbf{u}(x) = \sum_{i=1}^d \partial_{x_i} u_i(x)$ along
the standard Euclidean orthonormal basis. -/
theorem spatialDiv_eq_sum {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialDiv u x = ∑ i : Fin d, (fderiv ℝ u x (EuclideanSpace.single i 1)) i := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  rw [spatialDiv_def, LinearMap.trace_eq_matrix_trace ℝ b]
  simp [b, Matrix.trace, LinearMap.toMatrix_apply]

/-- Scalar advection $(\mathbf{u} \cdot \nabla \varphi)(x) = D\varphi(x)(\mathbf{u}(x))$. -/
def convectiveScalar {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ := fderiv ℝ φ x (u x)
theorem convectiveScalar_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    convectiveScalar u φ x = fderiv ℝ φ x (u x) := by rfl

/-- Vector advection $(\mathbf{u} \cdot \nabla \mathbf{u})(x) = D\mathbf{u}(x)(\mathbf{u}(x))$. -/
def convectiveVec {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := fderiv ℝ u x (u x)
theorem convectiveVec_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : convectiveVec u x = fderiv ℝ u x (u x) := by rfl

@[simp] theorem spatialDiv_const {d : ℕ} (v₀ x : EuclideanSpace ℝ (Fin d)) :
    spatialDiv (fun _ ↦ v₀) x = 0 := by simp [spatialDiv]
@[simp] theorem convectiveScalar_const_right {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : convectiveScalar u (fun _ ↦ c) x = 0 := by
  simp [convectiveScalar]
@[simp, grind =] theorem convectiveScalar_zero_left {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : convectiveScalar 0 φ x = 0 := by simp [convectiveScalar]
@[simp] theorem convectiveVec_const {d : ℕ} (v₀ x : EuclideanSpace ℝ (Fin d)) :
    convectiveVec (fun _ ↦ v₀) x = 0 := by simp [convectiveVec]
theorem spatialDiv_add {d : ℕ} {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    spatialDiv (fun y ↦ u y + v y) x = spatialDiv u x + spatialDiv v x := by
  rw [spatialDiv_def, fderiv_fun_add hu hv]; simp [spatialDiv_def]
theorem spatialDiv_const_smul {d : ℕ} (c : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) :
    spatialDiv (fun y ↦ c • u y) x = c * spatialDiv u x := by
  rw [spatialDiv_def, fderiv_fun_const_smul hu c]; simp [spatialDiv_def]
theorem convectiveScalar_add_right {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    convectiveScalar u (fun y ↦ φ y + ψ y) x =
      convectiveScalar u φ x + convectiveScalar u ψ x := by
  rw [convectiveScalar, fderiv_fun_add hφ hψ]; rfl
theorem convectiveScalar_const_smul_right {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (c : ℝ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hφ : DifferentiableAt ℝ φ x) :
    convectiveScalar u (fun y ↦ c * φ y) x = c * convectiveScalar u φ x := by
  rw [convectiveScalar, fderiv_const_mul hφ c]; rfl

/-- Scalar advection equals the Euclidean inner product of velocity and spatial `gradient`. -/
theorem convectiveScalar_eq_inner_gradient {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    convectiveScalar u φ x = ⟪u x, gradient φ x⟫_ℝ := by
  rw [convectiveScalar_def, inner_gradient_right, RCLike.conj_to_real]

/-- Divergence product rule $\nabla \cdot (\rho \mathbf{u}) = \langle \nabla \rho, \mathbf{u}
\rangle + \rho (\nabla \cdot \mathbf{u})$. -/
theorem spatialDiv_smul {d : ℕ} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hρ : DifferentiableAt ℝ ρ x) (hu : DifferentiableAt ℝ u x) :
    spatialDiv (fun y ↦ ρ y • u y) x = ⟪gradient ρ x, u x⟫_ℝ + ρ x * spatialDiv u x := by
  have hsmul : HasFDerivAt (ρ • u)
      (ρ x • fderiv ℝ u x + (fderiv ℝ ρ x).smulRight (u x)) x :=
    hρ.hasFDerivAt.smul hu.hasFDerivAt
  have hfn : (fun y ↦ ρ y • u y) = ρ • u := rfl
  rw [spatialDiv_def, hfn, hsmul.fderiv]
  change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (ρ x • (fderiv ℝ u x).toLinearMap + (fderiv ℝ ρ x).toLinearMap.smulRight (u x)) = _
  rw [map_add, map_smul, smul_eq_mul, LinearMap.trace_smulRight, ContinuousLinearMap.coe_coe,
    ← inner_gradient_left, spatialDiv_def, add_comm]

/-- Spatial `gradient` of a vertical lift $y \mapsto f_0(y_m)$ points along $\mathbf{k}$. -/
theorem gradient_verticalLift {m : ℕ} {f₀ : ℝ → ℝ} {f₀' : ℝ}
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hf : HasDerivAt f₀ f₀' (x (Fin.last m))) :
    gradient (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ f₀ (y (Fin.last m))) x =
      f₀' • verticalUnitVec m := by
  let projLast : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ :=
    PiLp.proj (𝕜 := ℝ) 2 (fun _ ↦ ℝ) (Fin.last m)
  have hcomp : HasFDerivAt (f₀ ∘ projLast) (f₀' • projLast) x :=
    hf.comp_hasFDerivAt x projLast.hasFDerivAt
  have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m + 1)))
      (f₀' • verticalUnitVec m) = f₀' • projLast := by
    ext v
    simp [projLast]
  exact (hasGradientAt_iff_hasFDerivAt.mpr (hdual.symm ▸ hcomp)).gradient

/-- The Euclidean Laplacian of an affine map $y \mapsto c_0 + L(y)$ vanishes identically. -/
theorem laplacian_const_add_clm_eq_zero {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (c₀ : F) (L : EuclideanSpace ℝ (Fin d) →L[ℝ] F)
    (x : EuclideanSpace ℝ (Fin d)) :
    Laplacian.laplacian (fun y ↦ c₀ + L y) x = 0 := by
  have hfd : fderiv ℝ (fun y ↦ c₀ + L y) = fun _ ↦ L := by
    ext y v
    simp
  rw [TauCeti.laplacian_eq_traceL, hfd, fderiv_const_apply, map_zero]

/-- The scalar Laplacian of an affine coordinate function $y \mapsto c_0 + c_1 y_i$ vanishes. -/
theorem laplacian_const_add_mul_coord {d : ℕ} (c₀ c₁ : ℝ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin d) ↦ c₀ + c₁ * y i) x = 0 :=
  laplacian_const_add_clm_eq_zero c₀ (c₁ • PiLp.proj (𝕜 := ℝ) 2 (fun _ ↦ ℝ) i) x

/-! ### 2. Moist Air Thermodynamics and Hydrostatic Reference State -/

/-- Gas-constant ratio offset $\varepsilon = R_v / R_d - 1$ between water vapor and dry air. -/
def moistureEpsilon (Rd Rv : ℝ) : ℝ := Rv / Rd - 1
theorem moistureEpsilon_def (Rd Rv : ℝ) : moistureEpsilon Rd Rv = Rv / Rd - 1 := by rfl
theorem moistureEpsilon_pos {Rd Rv : ℝ} (hRd : 0 < Rd) (hlt : Rd < Rv) :
    0 < moistureEpsilon Rd Rv := by rw [moistureEpsilon_def, sub_pos, one_lt_div hRd]; exact hlt

/-- Virtual temperature $T_v = T (1 + \varepsilon q_v)$ of moist air. -/
def virtualTemperature (T ε qv : ℝ) : ℝ := T * (1 + ε * qv)
theorem virtualTemperature_def (T ε qv : ℝ) : virtualTemperature T ε qv = T * (1 + ε * qv) := by rfl
@[simp, grind =] theorem virtualTemperature_dry (T ε : ℝ) : virtualTemperature T ε 0 = T := by
  simp [virtualTemperature]
theorem le_virtualTemperature {T ε qv : ℝ} (hT : 0 ≤ T) (hε : 0 ≤ ε) (hqv : 0 ≤ qv) :
    T ≤ virtualTemperature T ε qv := by rw [virtualTemperature_def]; nlinarith [mul_nonneg hε hqv]

/-- Thermodynamic equation of state $p = \rho R_d T_v$ for moist air pressure. -/
def moistPressure (ρ Rd Tv : ℝ) : ℝ := ρ * Rd * Tv
theorem moistPressure_def (ρ Rd Tv : ℝ) : moistPressure ρ Rd Tv = ρ * Rd * Tv := by rfl
theorem moistPressure_pos {ρ Rd Tv : ℝ} (hρ : 0 < ρ) (hRd : 0 < Rd) (hTv : 0 < Tv) :
    0 < moistPressure ρ Rd Tv := mul_pos (mul_pos hρ hRd) hTv

/-- Hydrostatic balance condition $\mathrm{d}p_0 / \mathrm{d}z = -\rho_0(z) g$. -/
def IsHydrostaticBalance (g : ℝ) (p₀ ρ₀ : ℝ → ℝ) : Prop := ∀ z : ℝ, HasDerivAt p₀ (-ρ₀ z * g) z
@[simp, grind =] theorem isHydrostaticBalance_iff {g : ℝ} {p₀ ρ₀ : ℝ → ℝ} :
    IsHydrostaticBalance g p₀ ρ₀ ↔ ∀ z : ℝ, HasDerivAt p₀ (-ρ₀ z * g) z := by rfl

/-- Horizontally uniform vertical reference state $(\rho_0, p_0, \theta_{v0}, q_{v0})$. -/
@[ext]
structure ReferenceAtmosphere where
  /-- Reference dry-air/background density profile $\rho_0(z)$. -/
  ρ₀ : ℝ → ℝ
  /-- Reference hydrostatic pressure profile $p_0(z)$. -/
  p₀ : ℝ → ℝ
  /-- Reference virtual potential temperature profile $\theta_{v0}(z)$. -/
  θv₀ : ℝ → ℝ
  /-- Reference water-vapor mixing ratio profile $q_{v0}(z)$. -/
  qv₀ : ℝ → ℝ

/-- Exponential density $\rho_0(z) = \rho_s \exp(-z / H)$ of an isothermal atmosphere. -/
def isothermalDensity (ρs H z : ℝ) : ℝ := ρs * Real.exp (-z / H)
theorem isothermalDensity_def (ρs H z : ℝ) : isothermalDensity ρs H z = ρs * Real.exp (-z / H) := by
  rfl

/-- Exponential pressure $p_0(z) = \rho_s g H \exp(-z / H)$ of an isothermal atmosphere. -/
def isothermalPressure (ρs g H z : ℝ) : ℝ := ρs * g * H * Real.exp (-z / H)
theorem isothermalPressure_def (ρs g H z : ℝ) :
    isothermalPressure ρs g H z = ρs * g * H * Real.exp (-z / H) := by rfl

/-- Non-degenerate isothermal reference atmosphere witness. -/
def isothermalReferenceAtmosphere (ρs g H θvs : ℝ) : ReferenceAtmosphere :=
  ⟨isothermalDensity ρs H, isothermalPressure ρs g H, fun _ ↦ θvs, fun _ ↦ 0⟩
@[simp, grind =] theorem isothermalReferenceAtmosphere_ρ₀ (ρs g H θvs : ℝ) :
    (isothermalReferenceAtmosphere ρs g H θvs).ρ₀ = isothermalDensity ρs H := by rfl
@[simp, grind =] theorem isothermalReferenceAtmosphere_p₀ (ρs g H θvs : ℝ) :
    (isothermalReferenceAtmosphere ρs g H θvs).p₀ = isothermalPressure ρs g H := by rfl
@[simp, grind =] theorem isothermalReferenceAtmosphere_θv₀ (ρs g H θvs : ℝ) :
    (isothermalReferenceAtmosphere ρs g H θvs).θv₀ = fun _ ↦ θvs := by rfl
@[simp, grind =] theorem isothermalReferenceAtmosphere_qv₀ (ρs g H θvs : ℝ) :
    (isothermalReferenceAtmosphere ρs g H θvs).qv₀ = fun _ ↦ 0 := by rfl
theorem isothermalDensity_pos {ρs : ℝ} (hρs : 0 < ρs) (H z : ℝ) : 0 < isothermalDensity ρs H z :=
  mul_pos hρs (Real.exp_pos _)

/-- An isothermal atmosphere with $H \neq 0$ satisfies exact hydrostatic balance. -/
theorem isHydrostaticBalance_isothermal (ρs g : ℝ) {H : ℝ} (hH : H ≠ 0) :
    IsHydrostaticBalance g (isothermalPressure ρs g H) (isothermalDensity ρs H) := by
  intro z
  have hmul : HasDerivAt (isothermalPressure ρs g H)
      ((ρs * g * H) * (Real.exp (-z / H) * (-1 / H))) z :=
    (((hasDerivAt_id z).neg.div_const H).exp).const_mul (ρs * g * H)
  refine hmul.congr_deriv ?_; rw [isothermalDensity_def]; field_simp [hH]

/-! ### 3. Prognostic State Vector and Nonhydrostatic Moist Navier–Stokes Equations -/

/-- Prognostic state vector $\mathbf{q} = (\rho', \mathbf{u}^\mathsf{T}, \theta_v', q_v', q_c,
q_r)^\mathsf{T}$ in $(m + 1)$ spatial dimensions. -/
@[ext]
structure MoistState (m : ℕ) where
  /-- Density perturbation $\rho'$ about the hydrostatic reference profile. -/
  ρPrime : ℝ
  /-- Velocity vector $\mathbf{u} \in \mathbb{R}^{m + 1}$. -/
  vel : EuclideanSpace ℝ (Fin (m + 1))
  /-- Virtual potential temperature perturbation $\theta_v'$. -/
  θvPrime : ℝ
  /-- Water-vapor mixing ratio perturbation $q_v'$. -/
  qvPrime : ℝ
  /-- Cloud-water mixing ratio $q_c$. -/
  qc : ℝ
  /-- Rain-water mixing ratio $q_r$. -/
  qr : ℝ
instance (m : ℕ) : Zero (MoistState m) := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩
instance (m : ℕ) : Add (MoistState m) :=
  ⟨fun p q ↦ ⟨p.ρPrime + q.ρPrime, p.vel + q.vel, p.θvPrime + q.θvPrime,
    p.qvPrime + q.qvPrime, p.qc + q.qc, p.qr + q.qr⟩⟩
instance (m : ℕ) : Neg (MoistState m) :=
  ⟨fun q ↦ ⟨-q.ρPrime, -q.vel, -q.θvPrime, -q.qvPrime, -q.qc, -q.qr⟩⟩
instance (m : ℕ) : Sub (MoistState m) :=
  ⟨fun p q ↦ ⟨p.ρPrime - q.ρPrime, p.vel - q.vel, p.θvPrime - q.θvPrime,
    p.qvPrime - q.qvPrime, p.qc - q.qc, p.qr - q.qr⟩⟩
instance (m : ℕ) : SMul ℝ (MoistState m) :=
  ⟨fun c q ↦ ⟨c * q.ρPrime, c • q.vel, c * q.θvPrime, c * q.qvPrime, c * q.qc, c * q.qr⟩⟩
@[simp, grind =] theorem MoistState.zero_ρPrime (m : ℕ) : (0 : MoistState m).ρPrime = 0 := by rfl
@[simp, grind =] theorem MoistState.zero_vel (m : ℕ) : (0 : MoistState m).vel = 0 := by rfl
@[simp, grind =] theorem MoistState.zero_θvPrime (m : ℕ) : (0 : MoistState m).θvPrime = 0 := by rfl
@[simp, grind =] theorem MoistState.zero_qvPrime (m : ℕ) : (0 : MoistState m).qvPrime = 0 := by rfl
@[simp, grind =] theorem MoistState.zero_qc (m : ℕ) : (0 : MoistState m).qc = 0 := by rfl
@[simp, grind =] theorem MoistState.zero_qr (m : ℕ) : (0 : MoistState m).qr = 0 := by rfl
@[simp, grind =] theorem MoistState.add_ρPrime {m : ℕ} (p q : MoistState m) :
    (p + q).ρPrime = p.ρPrime + q.ρPrime := by rfl
@[simp, grind =] theorem MoistState.add_vel {m : ℕ} (p q : MoistState m) :
    (p + q).vel = p.vel + q.vel := by rfl
@[simp, grind =] theorem MoistState.add_θvPrime {m : ℕ} (p q : MoistState m) :
    (p + q).θvPrime = p.θvPrime + q.θvPrime := by rfl
@[simp, grind =] theorem MoistState.add_qvPrime {m : ℕ} (p q : MoistState m) :
    (p + q).qvPrime = p.qvPrime + q.qvPrime := by rfl
@[simp, grind =] theorem MoistState.add_qc {m : ℕ} (p q : MoistState m) :
    (p + q).qc = p.qc + q.qc := by rfl
@[simp, grind =] theorem MoistState.add_qr {m : ℕ} (p q : MoistState m) :
    (p + q).qr = p.qr + q.qr := by rfl
@[simp, grind =] theorem MoistState.neg_ρPrime {m : ℕ} (q : MoistState m) :
    (-q).ρPrime = -q.ρPrime := by rfl
@[simp, grind =] theorem MoistState.neg_vel {m : ℕ} (q : MoistState m) : (-q).vel = -q.vel := by rfl
@[simp, grind =] theorem MoistState.neg_θvPrime {m : ℕ} (q : MoistState m) :
    (-q).θvPrime = -q.θvPrime := by rfl
@[simp, grind =] theorem MoistState.neg_qvPrime {m : ℕ} (q : MoistState m) :
    (-q).qvPrime = -q.qvPrime := by rfl
@[simp, grind =] theorem MoistState.neg_qc {m : ℕ} (q : MoistState m) : (-q).qc = -q.qc := by rfl
@[simp, grind =] theorem MoistState.neg_qr {m : ℕ} (q : MoistState m) : (-q).qr = -q.qr := by rfl
@[simp, grind =] theorem MoistState.sub_ρPrime {m : ℕ} (p q : MoistState m) :
    (p - q).ρPrime = p.ρPrime - q.ρPrime := by rfl
@[simp, grind =] theorem MoistState.sub_vel {m : ℕ} (p q : MoistState m) :
    (p - q).vel = p.vel - q.vel := by rfl
@[simp, grind =] theorem MoistState.sub_θvPrime {m : ℕ} (p q : MoistState m) :
    (p - q).θvPrime = p.θvPrime - q.θvPrime := by rfl
@[simp, grind =] theorem MoistState.sub_qvPrime {m : ℕ} (p q : MoistState m) :
    (p - q).qvPrime = p.qvPrime - q.qvPrime := by rfl
@[simp, grind =] theorem MoistState.sub_qc {m : ℕ} (p q : MoistState m) :
    (p - q).qc = p.qc - q.qc := by rfl
@[simp, grind =] theorem MoistState.sub_qr {m : ℕ} (p q : MoistState m) :
    (p - q).qr = p.qr - q.qr := by rfl
@[simp, grind =] theorem MoistState.smul_ρPrime {m : ℕ} (c : ℝ) (q : MoistState m) :
    (c • q).ρPrime = c * q.ρPrime := by rfl
@[simp, grind =] theorem MoistState.smul_vel {m : ℕ} (c : ℝ) (q : MoistState m) :
    (c • q).vel = c • q.vel := by rfl
@[simp, grind =] theorem MoistState.smul_θvPrime {m : ℕ} (c : ℝ) (q : MoistState m) :
    (c • q).θvPrime = c * q.θvPrime := by rfl
@[simp, grind =] theorem MoistState.smul_qvPrime {m : ℕ} (c : ℝ) (q : MoistState m) :
    (c • q).qvPrime = c * q.qvPrime := by rfl
@[simp, grind =] theorem MoistState.smul_qc {m : ℕ} (c : ℝ) (q : MoistState m) :
    (c • q).qc = c * q.qc := by rfl
@[simp, grind =] theorem MoistState.smul_qr {m : ℕ} (c : ℝ) (q : MoistState m) :
    (c • q).qr = c * q.qr := by rfl
instance (m : ℕ) : AddCommGroup (MoistState m) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  neg_add_cancel _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
instance (m : ℕ) : Module ℝ (MoistState m) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_assoc, mul_smul]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [mul_add]
  add_smul _ _ _ := by ext <;> simp [add_mul, add_smul]
  zero_smul _ := by ext <;> simp

/-- Kessler moist microphysical source tendencies $(S_{\theta_v'}, S_v, S_c, S_r)$; `0` models the
LSP pure-transport regime. -/
@[ext]
structure MicrophysicsTendency where
  /-- Latent-heat microphysical tendency $S_{\theta_v'}$ for virtual potential temperature. -/
  sThetaV : ℝ
  /-- Microphysical source tendency $S_v$ for water vapor. -/
  sQv : ℝ
  /-- Microphysical source tendency $S_c$ for cloud water. -/
  sQc : ℝ
  /-- Microphysical source tendency $S_r$ for rain water. -/
  sQr : ℝ
instance : Zero MicrophysicsTendency := ⟨⟨0, 0, 0, 0⟩⟩
instance : Add MicrophysicsTendency :=
  ⟨fun a b ↦ ⟨a.sThetaV + b.sThetaV, a.sQv + b.sQv, a.sQc + b.sQc, a.sQr + b.sQr⟩⟩
instance : Neg MicrophysicsTendency := ⟨fun a ↦ ⟨-a.sThetaV, -a.sQv, -a.sQc, -a.sQr⟩⟩
instance : Sub MicrophysicsTendency :=
  ⟨fun a b ↦ ⟨a.sThetaV - b.sThetaV, a.sQv - b.sQv, a.sQc - b.sQc, a.sQr - b.sQr⟩⟩
instance : SMul ℝ MicrophysicsTendency :=
  ⟨fun c a ↦ ⟨c * a.sThetaV, c * a.sQv, c * a.sQc, c * a.sQr⟩⟩
@[simp, grind =] theorem MicrophysicsTendency.zero_sThetaV :
    (0 : MicrophysicsTendency).sThetaV = 0 := by rfl
@[simp, grind =] theorem MicrophysicsTendency.zero_sQv :
    (0 : MicrophysicsTendency).sQv = 0 := by rfl
@[simp, grind =] theorem MicrophysicsTendency.zero_sQc :
    (0 : MicrophysicsTendency).sQc = 0 := by rfl
@[simp, grind =] theorem MicrophysicsTendency.zero_sQr :
    (0 : MicrophysicsTendency).sQr = 0 := by rfl
@[simp, grind =] theorem MicrophysicsTendency.add_sThetaV (a b : MicrophysicsTendency) :
    (a + b).sThetaV = a.sThetaV + b.sThetaV := by rfl
@[simp, grind =] theorem MicrophysicsTendency.add_sQv (a b : MicrophysicsTendency) :
    (a + b).sQv = a.sQv + b.sQv := by rfl
@[simp, grind =] theorem MicrophysicsTendency.add_sQc (a b : MicrophysicsTendency) :
    (a + b).sQc = a.sQc + b.sQc := by rfl
@[simp, grind =] theorem MicrophysicsTendency.add_sQr (a b : MicrophysicsTendency) :
    (a + b).sQr = a.sQr + b.sQr := by rfl
@[simp, grind =] theorem MicrophysicsTendency.neg_sThetaV (a : MicrophysicsTendency) :
    (-a).sThetaV = -a.sThetaV := by rfl
@[simp, grind =] theorem MicrophysicsTendency.neg_sQv (a : MicrophysicsTendency) :
    (-a).sQv = -a.sQv := by rfl
@[simp, grind =] theorem MicrophysicsTendency.neg_sQc (a : MicrophysicsTendency) :
    (-a).sQc = -a.sQc := by rfl
@[simp, grind =] theorem MicrophysicsTendency.neg_sQr (a : MicrophysicsTendency) :
    (-a).sQr = -a.sQr := by rfl
@[simp, grind =] theorem MicrophysicsTendency.sub_sThetaV (a b : MicrophysicsTendency) :
    (a - b).sThetaV = a.sThetaV - b.sThetaV := by rfl
@[simp, grind =] theorem MicrophysicsTendency.sub_sQv (a b : MicrophysicsTendency) :
    (a - b).sQv = a.sQv - b.sQv := by rfl
@[simp, grind =] theorem MicrophysicsTendency.sub_sQc (a b : MicrophysicsTendency) :
    (a - b).sQc = a.sQc - b.sQc := by rfl
@[simp, grind =] theorem MicrophysicsTendency.sub_sQr (a b : MicrophysicsTendency) :
    (a - b).sQr = a.sQr - b.sQr := by rfl
@[simp, grind =] theorem MicrophysicsTendency.smul_sThetaV (c : ℝ) (a : MicrophysicsTendency) :
    (c • a).sThetaV = c * a.sThetaV := by rfl
@[simp, grind =] theorem MicrophysicsTendency.smul_sQv (c : ℝ) (a : MicrophysicsTendency) :
    (c • a).sQv = c * a.sQv := by rfl
@[simp, grind =] theorem MicrophysicsTendency.smul_sQc (c : ℝ) (a : MicrophysicsTendency) :
    (c • a).sQc = c * a.sQc := by rfl
@[simp, grind =] theorem MicrophysicsTendency.smul_sQr (c : ℝ) (a : MicrophysicsTendency) :
    (c • a).sQr = c * a.sQr := by rfl
instance : AddCommGroup MicrophysicsTendency where
  nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  neg_add_cancel _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
instance : Module ℝ MicrophysicsTendency where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_assoc]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [mul_add]
  add_smul _ _ _ := by ext <;> simp [add_mul]
  zero_smul _ := by ext <;> simp

/-- Linear injection of microphysical tendencies into `MoistState m` with zero mass/momentum. -/
def microphysicsToMoistState (m : ℕ) : MicrophysicsTendency →ₗ[ℝ] MoistState m where
  toFun s := ⟨0, 0, s.sThetaV, s.sQv, s.sQc, s.sQr⟩
  map_add' a b := by
    change _ = (⟨0, 0, a.sThetaV, a.sQv, a.sQc, a.sQr⟩ : MoistState m) +
      ⟨0, 0, b.sThetaV, b.sQv, b.sQc, b.sQr⟩
    ext <;> simp
  map_smul' c a := by
    change _ = c • (⟨0, 0, a.sThetaV, a.sQv, a.sQc, a.sQr⟩ : MoistState m)
    ext <;> simp
@[simp, grind =] theorem microphysicsToMoistState_ρPrime (m : ℕ) (s : MicrophysicsTendency) :
    (microphysicsToMoistState m s).ρPrime = 0 := by rfl
@[simp, grind =] theorem microphysicsToMoistState_vel (m : ℕ) (s : MicrophysicsTendency) :
    (microphysicsToMoistState m s).vel = 0 := by rfl
@[simp, grind =] theorem microphysicsToMoistState_θvPrime (m : ℕ) (s : MicrophysicsTendency) :
    (microphysicsToMoistState m s).θvPrime = s.sThetaV := by rfl
@[simp, grind =] theorem microphysicsToMoistState_qvPrime (m : ℕ) (s : MicrophysicsTendency) :
    (microphysicsToMoistState m s).qvPrime = s.sQv := by rfl
@[simp, grind =] theorem microphysicsToMoistState_qc (m : ℕ) (s : MicrophysicsTendency) :
    (microphysicsToMoistState m s).qc = s.sQc := by rfl
@[simp, grind =] theorem microphysicsToMoistState_qr (m : ℕ) (s : MicrophysicsTendency) :
    (microphysicsToMoistState m s).qr = s.sQr := by rfl

/-- Physical parameters $(g, \varepsilon, \nu)$ of the moist atmospheric governing equations. -/
@[ext]
structure MoistParameters where
  /-- Gravitational acceleration $g$. -/
  g : ℝ
  /-- Gas-constant ratio excess $\varepsilon = R_v / R_d - 1$. -/
  ε : ℝ
  /-- Kinematic viscosity / diffusivity coefficient $\nu$. -/
  ν : ℝ

/-- Moist buoyancy acceleration vector
$-g \left(\frac{\rho'}{\rho_0(z) + \rho'} - \varepsilon q_v' + q_c + q_r\right) \mathbf{k}$. -/
def buoyancyVec {m : ℕ} (params : MoistParameters) (ref : ReferenceAtmosphere)
    (st : MoistState m) (z : ℝ) : EuclideanSpace ℝ (Fin (m + 1)) :=
  -(params.g * (st.ρPrime / (ref.ρ₀ z + st.ρPrime) - params.ε * st.qvPrime + st.qc + st.qr)) •
    verticalUnitVec m
theorem buoyancyVec_def {m : ℕ} (params : MoistParameters) (ref : ReferenceAtmosphere)
    (st : MoistState m) (z : ℝ) :
    buoyancyVec params ref st z =
      -(params.g * (st.ρPrime / (ref.ρ₀ z + st.ρPrime) - params.ε * st.qvPrime + st.qc + st.qr)) •
        verticalUnitVec m := by rfl
@[simp, grind =] theorem buoyancyVec_zero {m : ℕ} (params : MoistParameters)
    (ref : ReferenceAtmosphere) (z : ℝ) :
    buoyancyVec params ref (0 : MoistState m) z = 0 := by simp [buoyancyVec]

/-- Additive decomposition of moist buoyancy into dry density perturbation, virtual water vapor
uplift, and condensate loading. -/
theorem buoyancyVec_decomposition {m : ℕ} (params : MoistParameters) (ref : ReferenceAtmosphere)
    (st : MoistState m) (z : ℝ) :
    buoyancyVec params ref st z =
      (-(params.g * (st.ρPrime / (ref.ρ₀ z + st.ρPrime)))) • verticalUnitVec m +
        (params.g * params.ε * st.qvPrime) • verticalUnitVec m +
        (-(params.g * (st.qc + st.qr))) • verticalUnitVec m := by
  rw [buoyancyVec_def, ← add_smul, ← add_smul]; congr 1; ring

/-- Right-hand side spatial tendency operator $\mathcal{S}(\mathbf{q})$ of the nonhydrostatic
moist compressible Navier–Stokes equations. -/
def moistTendencyOp {m : ℕ} (params : MoistParameters) (ref : ReferenceAtmosphere)
    (pPrime : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (src : EuclideanSpace ℝ (Fin (m + 1)) → MicrophysicsTendency)
    (q : EuclideanSpace ℝ (Fin (m + 1)) → MoistState m)
    (x : EuclideanSpace ℝ (Fin (m + 1))) : MoistState m where
  ρPrime := -spatialDiv (fun y ↦ (ref.ρ₀ (y (Fin.last m)) + (q y).ρPrime) • (q y).vel) x
  vel :=
    -convectiveVec (fun y ↦ (q y).vel) x -
      (1 / (ref.ρ₀ (x (Fin.last m)) + (q x).ρPrime)) • gradient pPrime x -
      (params.g * ((q x).ρPrime / (ref.ρ₀ (x (Fin.last m)) + (q x).ρPrime) -
        params.ε * (q x).qvPrime + (q x).qc + (q x).qr)) • verticalUnitVec m +
      params.ν • Laplacian.laplacian (fun y ↦ (q y).vel) x
  θvPrime :=
    -convectiveScalar (fun y ↦ (q y).vel) (fun y ↦ ref.θv₀ (y (Fin.last m)) + (q y).θvPrime) x +
      (src x).sThetaV + params.ν * Laplacian.laplacian (fun y ↦ (q y).θvPrime) x
  qvPrime :=
    -convectiveScalar (fun y ↦ (q y).vel) (fun y ↦ ref.qv₀ (y (Fin.last m)) + (q y).qvPrime) x +
      (src x).sQv + params.ν * Laplacian.laplacian (fun y ↦ (q y).qvPrime) x
  qc :=
    -convectiveScalar (fun y ↦ (q y).vel) (fun y ↦ (q y).qc) x +
      (src x).sQc + params.ν * Laplacian.laplacian (fun y ↦ (q y).qc) x
  qr :=
    -convectiveScalar (fun y ↦ (q y).vel) (fun y ↦ (q y).qr) x +
      (src x).sQr + params.ν * Laplacian.laplacian (fun y ↦ (q y).qr) x
theorem moistTendencyOp_ρPrime {m : ℕ} (params : MoistParameters) (ref : ReferenceAtmosphere)
    (pPrime : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (src : EuclideanSpace ℝ (Fin (m + 1)) → MicrophysicsTendency)
    (q : EuclideanSpace ℝ (Fin (m + 1)) → MoistState m) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    (moistTendencyOp params ref pPrime src q x).ρPrime =
      -spatialDiv (fun y ↦ (ref.ρ₀ (y (Fin.last m)) + (q y).ρPrime) • (q y).vel) x := by rfl
theorem moistTendencyOp_vel {m : ℕ} (params : MoistParameters) (ref : ReferenceAtmosphere)
    (pPrime : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (src : EuclideanSpace ℝ (Fin (m + 1)) → MicrophysicsTendency)
    (q : EuclideanSpace ℝ (Fin (m + 1)) → MoistState m) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    (moistTendencyOp params ref pPrime src q x).vel =
      -convectiveVec (fun y ↦ (q y).vel) x -
        (1 / (ref.ρ₀ (x (Fin.last m)) + (q x).ρPrime)) • gradient pPrime x +
        buoyancyVec params ref (q x) (x (Fin.last m)) +
        params.ν • Laplacian.laplacian (fun y ↦ (q y).vel) x := by
  simp [moistTendencyOp, buoyancyVec, sub_eq_add_neg, neg_smul]
theorem moistTendencyOp_θvPrime {m : ℕ} (params : MoistParameters) (ref : ReferenceAtmosphere)
    (pPrime : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (src : EuclideanSpace ℝ (Fin (m + 1)) → MicrophysicsTendency)
    (q : EuclideanSpace ℝ (Fin (m + 1)) → MoistState m) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    (moistTendencyOp params ref pPrime src q x).θvPrime =
      -convectiveScalar (fun y ↦ (q y).vel) (fun y ↦ ref.θv₀ (y (Fin.last m)) + (q y).θvPrime) x +
        (src x).sThetaV + params.ν * Laplacian.laplacian (fun y ↦ (q y).θvPrime) x := by rfl
theorem moistTendencyOp_qvPrime {m : ℕ} (params : MoistParameters) (ref : ReferenceAtmosphere)
    (pPrime : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (src : EuclideanSpace ℝ (Fin (m + 1)) → MicrophysicsTendency)
    (q : EuclideanSpace ℝ (Fin (m + 1)) → MoistState m) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    (moistTendencyOp params ref pPrime src q x).qvPrime =
      -convectiveScalar (fun y ↦ (q y).vel) (fun y ↦ ref.qv₀ (y (Fin.last m)) + (q y).qvPrime) x +
        (src x).sQv + params.ν * Laplacian.laplacian (fun y ↦ (q y).qvPrime) x := by rfl
theorem moistTendencyOp_qc {m : ℕ} (params : MoistParameters) (ref : ReferenceAtmosphere)
    (pPrime : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (src : EuclideanSpace ℝ (Fin (m + 1)) → MicrophysicsTendency)
    (q : EuclideanSpace ℝ (Fin (m + 1)) → MoistState m) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    (moistTendencyOp params ref pPrime src q x).qc =
      -convectiveScalar (fun y ↦ (q y).vel) (fun y ↦ (q y).qc) x +
        (src x).sQc + params.ν * Laplacian.laplacian (fun y ↦ (q y).qc) x := by rfl
theorem moistTendencyOp_qr {m : ℕ} (params : MoistParameters) (ref : ReferenceAtmosphere)
    (pPrime : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (src : EuclideanSpace ℝ (Fin (m + 1)) → MicrophysicsTendency)
    (q : EuclideanSpace ℝ (Fin (m + 1)) → MoistState m) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    (moistTendencyOp params ref pPrime src q x).qr =
      -convectiveScalar (fun y ↦ (q y).vel) (fun y ↦ (q y).qr) x +
        (src x).sQr + params.ν * Laplacian.laplacian (fun y ↦ (q y).qr) x := by rfl

/-- Pointwise classical spatial regularity for the compressible viscous moist Navier–Stokes
system at `x ∈ ℝ^{m+1}`: first-order differentiability of vertical reference profiles
`ref.{ρ₀, θv₀, qv₀}`, pressure perturbation `pPrime`, and density perturbation `ρPrime`, together
with $C^2$ regularity (`ContDiffAt ℝ 2`) of velocity and scalar mixing-ratio / potential-temperature
fields so that advection, divergence, pressure-gradient, and viscous Laplacian operators act on
differentiable fields rather than totalized non-differentiable defaults. -/
def IsSpatiallyRegularMoistField {m : ℕ} (ref : ReferenceAtmosphere)
    (pPrime : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (q : EuclideanSpace ℝ (Fin (m + 1)) → MoistState m)
    (x : EuclideanSpace ℝ (Fin (m + 1))) : Prop :=
  DifferentiableAt ℝ ref.ρ₀ (x (Fin.last m)) ∧
    DifferentiableAt ℝ ref.θv₀ (x (Fin.last m)) ∧
    DifferentiableAt ℝ ref.qv₀ (x (Fin.last m)) ∧
    DifferentiableAt ℝ pPrime x ∧
    DifferentiableAt ℝ (fun y ↦ (q y).ρPrime) x ∧
    ContDiffAt ℝ 2 (fun y ↦ (q y).vel) x ∧
    ContDiffAt ℝ 2 (fun y ↦ (q y).θvPrime) x ∧
    ContDiffAt ℝ 2 (fun y ↦ (q y).qvPrime) x ∧
    ContDiffAt ℝ 2 (fun y ↦ (q y).qc) x ∧
    ContDiffAt ℝ 2 (fun y ↦ (q y).qr) x

@[simp, grind =] theorem isSpatiallyRegularMoistField_iff {m : ℕ} {ref : ReferenceAtmosphere}
    {pPrime : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {q : EuclideanSpace ℝ (Fin (m + 1)) → MoistState m}
    {x : EuclideanSpace ℝ (Fin (m + 1))} :
    IsSpatiallyRegularMoistField ref pPrime q x ↔
      DifferentiableAt ℝ ref.ρ₀ (x (Fin.last m)) ∧
        DifferentiableAt ℝ ref.θv₀ (x (Fin.last m)) ∧
        DifferentiableAt ℝ ref.qv₀ (x (Fin.last m)) ∧
        DifferentiableAt ℝ pPrime x ∧
        DifferentiableAt ℝ (fun y ↦ (q y).ρPrime) x ∧
        ContDiffAt ℝ 2 (fun y ↦ (q y).vel) x ∧
        ContDiffAt ℝ 2 (fun y ↦ (q y).θvPrime) x ∧
        ContDiffAt ℝ 2 (fun y ↦ (q y).qvPrime) x ∧
        ContDiffAt ℝ 2 (fun y ↦ (q y).qc) x ∧
        ContDiffAt ℝ 2 (fun y ↦ (q y).qr) x := by rfl

/-- `isothermalDensity` is differentiable at every height `z : ℝ`. -/
theorem differentiableAt_isothermalDensity (ρs H z : ℝ) :
    DifferentiableAt ℝ (isothermalDensity ρs H) z := by
  have hfn : isothermalDensity ρs H = fun w : ℝ ↦ ρs * Real.exp (-w / H) :=
    funext (isothermalDensity_def ρs H)
  rw [hfn]
  exact (((hasDerivAt_id z).neg.div_const H).exp.const_mul ρs).differentiableAt

/-- Compact classical evolution predicate $\partial_t \mathbf{q} = \mathcal{S}(\mathbf{q})$ on
$\Omega$ and $t \in (0, t_f]$ with classical spatial regularity (`IsSpatiallyRegularMoistField`) and
strictly positive total air density $\rho_0(z) + \rho' > 0$. -/
def IsMoistEvolution {m : ℕ} (params : MoistParameters) (ref : ReferenceAtmosphere)
    (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))) (tf : ℝ)
    (pPrime : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (src : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → MicrophysicsTendency)
    (q : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → MoistState m) : Prop :=
  ∀ t ∈ Set.Ioc 0 tf, ∀ x ∈ Ω,
    let S := moistTendencyOp params ref (pPrime t) (src t) (q t) x
    IsSpatiallyRegularMoistField ref (pPrime t) (q t) x ∧
      0 < ref.ρ₀ (x (Fin.last m)) + (q t x).ρPrime ∧
      HasDerivAt (fun τ ↦ (q τ x).ρPrime) S.ρPrime t ∧
      HasDerivAt (fun τ ↦ (q τ x).vel) S.vel t ∧
      HasDerivAt (fun τ ↦ (q τ x).θvPrime) S.θvPrime t ∧
      HasDerivAt (fun τ ↦ (q τ x).qvPrime) S.qvPrime t ∧
      HasDerivAt (fun τ ↦ (q τ x).qc) S.qc t ∧
      HasDerivAt (fun τ ↦ (q τ x).qr) S.qr t
@[simp, grind =] theorem isMoistEvolution_iff {m : ℕ} {params : MoistParameters}
    {ref : ReferenceAtmosphere} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {tf : ℝ}
    {pPrime : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {src : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → MicrophysicsTendency}
    {q : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → MoistState m} :
    IsMoistEvolution params ref Ω tf pPrime src q ↔
      ∀ t ∈ Set.Ioc 0 tf, ∀ x ∈ Ω,
        let S := moistTendencyOp params ref (pPrime t) (src t) (q t) x
        IsSpatiallyRegularMoistField ref (pPrime t) (q t) x ∧
          0 < ref.ρ₀ (x (Fin.last m)) + (q t x).ρPrime ∧
          HasDerivAt (fun τ ↦ (q τ x).ρPrime) S.ρPrime t ∧
          HasDerivAt (fun τ ↦ (q τ x).vel) S.vel t ∧
          HasDerivAt (fun τ ↦ (q τ x).θvPrime) S.θvPrime t ∧
          HasDerivAt (fun τ ↦ (q τ x).qvPrime) S.qvPrime t ∧
          HasDerivAt (fun τ ↦ (q τ x).qc) S.qc t ∧
          HasDerivAt (fun τ ↦ (q τ x).qr) S.qr t := by rfl

/-- At a resting unperturbed hydrostatic reference state, `moistTendencyOp` vanishes. -/
@[simp, grind =] theorem moistTendencyOp_zero {m : ℕ} (params : MoistParameters)
    (ref : ReferenceAtmosphere) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    moistTendencyOp params ref 0 0 (0 : EuclideanSpace ℝ (Fin (m + 1)) → MoistState m) x = 0 := by
  ext <;> simp [moistTendencyOp, convectiveScalar]

/-- Resting hydrostatic equilibrium ($\mathbf{q} = 0$, $p' = 0$, $\mathrm{src} = 0$) satisfies
`IsMoistEvolution` whenever $\rho_0(z) > 0$ and the vertical reference profiles are differentiable.
-/
theorem isMoistEvolution_zero {m : ℕ} (params : MoistParameters) {ref : ReferenceAtmosphere}
    (hρ₀ : ∀ z : ℝ, 0 < ref.ρ₀ z)
    (hρ₀_diff : ∀ z : ℝ, DifferentiableAt ℝ ref.ρ₀ z)
    (hθv₀_diff : ∀ z : ℝ, DifferentiableAt ℝ ref.θv₀ z)
    (hqv₀_diff : ∀ z : ℝ, DifferentiableAt ℝ ref.qv₀ z)
    (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))) (tf : ℝ) :
    IsMoistEvolution params ref Ω tf 0 0
      (0 : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → MoistState m) := by
  intro t _ x _
  dsimp only
  simp only [moistTendencyOp_zero, Pi.zero_apply, MoistState.zero_ρPrime, add_zero,
    MoistState.zero_vel, MoistState.zero_θvPrime, MoistState.zero_qvPrime,
    MoistState.zero_qc, MoistState.zero_qr, isSpatiallyRegularMoistField_iff]
  exact ⟨⟨hρ₀_diff _, hθv₀_diff _, hqv₀_diff _, differentiableAt_const 0,
    differentiableAt_const 0, contDiffAt_const, contDiffAt_const, contDiffAt_const,
    contDiffAt_const, contDiffAt_const⟩,
    hρ₀ (x (Fin.last m)), hasDerivAt_const t (0 : ℝ), hasDerivAt_const t 0,
    hasDerivAt_const t (0 : ℝ), hasDerivAt_const t (0 : ℝ), hasDerivAt_const t (0 : ℝ),
    hasDerivAt_const t (0 : ℝ)⟩

/-- Concrete isothermal reference atmosphere satisfying both hydrostatic balance and resting
moist evolution. -/
theorem isMoistEvolution_isothermal_equilibrium {m : ℕ} (params : MoistParameters)
    {ρs H : ℝ} (hρs : 0 < ρs) (hH : H ≠ 0) (θvs : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))) (tf : ℝ) :
    IsHydrostaticBalance params.g
        (isothermalReferenceAtmosphere ρs params.g H θvs).p₀
        (isothermalReferenceAtmosphere ρs params.g H θvs).ρ₀ ∧
      IsMoistEvolution params (isothermalReferenceAtmosphere ρs params.g H θvs) Ω tf 0 0
        (0 : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → MoistState m) :=
  ⟨isHydrostaticBalance_isothermal ρs params.g hH,
   isMoistEvolution_zero params
     (fun z ↦ isothermalDensity_pos hρs H z)
     (fun z ↦ differentiableAt_isothermalDensity ρs H z)
     (fun _ ↦ differentiableAt_const θvs)
     (fun _ ↦ differentiableAt_const 0)
     Ω tf⟩

/-- Difference between SSP (`src`) and LSP (`0` microphysics) tendency operators. -/
theorem moistTendencyOp_sub_zero_src {m : ℕ} (params : MoistParameters) (ref : ReferenceAtmosphere)
    (pPrime : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (src : EuclideanSpace ℝ (Fin (m + 1)) → MicrophysicsTendency)
    (q : EuclideanSpace ℝ (Fin (m + 1)) → MoistState m) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    moistTendencyOp params ref pPrime src q x - moistTendencyOp params ref pPrime 0 q x =
      microphysicsToMoistState m (src x) := by ext <;> simp [moistTendencyOp]

/-! ### 4. Implicit Rayleigh Sponge Layer -/

/-- Rayleigh sponge damping coefficient
$R_w(z) = R_{\max} \sin^2\left[\frac{\pi}{2}\left(\frac{z - z_b}{z_t - z_b}\right)\right]$. -/
def rayleighSpongeCoeff (Rmax zb zt z : ℝ) : ℝ :=
  Rmax * Real.sin ((Real.pi / 2) * ((z - zb) / (zt - zb))) ^ 2
theorem rayleighSpongeCoeff_def (Rmax zb zt z : ℝ) :
    rayleighSpongeCoeff Rmax zb zt z =
      Rmax * Real.sin ((Real.pi / 2) * ((z - zb) / (zt - zb))) ^ 2 := by rfl
@[simp, grind =] theorem rayleighSpongeCoeff_at_bottom (Rmax zb zt : ℝ) :
    rayleighSpongeCoeff Rmax zb zt zb = 0 := by simp [rayleighSpongeCoeff]
@[simp, grind =] theorem rayleighSpongeCoeff_at_top (Rmax : ℝ) {zb zt : ℝ} (h : zb ≠ zt) :
    rayleighSpongeCoeff Rmax zb zt zt = Rmax := by
  simp [rayleighSpongeCoeff, div_self (sub_ne_zero.mpr h.symm)]
theorem rayleighSpongeCoeff_nonneg {Rmax : ℝ} (hR : 0 ≤ Rmax) (zb zt z : ℝ) :
    0 ≤ rayleighSpongeCoeff Rmax zb zt z := mul_nonneg hR (sq_nonneg _)
theorem rayleighSpongeCoeff_le {Rmax zb zt : ℝ} (hR : 0 ≤ Rmax) (hz : zb < zt) (z : ℝ) :
    rayleighSpongeCoeff Rmax zb zt z ≤ Rmax := by
  suffices rayleighSpongeCoeff Rmax zb zt z ≤ rayleighSpongeCoeff Rmax zb zt zt by
    rwa [rayleighSpongeCoeff_at_top Rmax hz.ne] at this
  rw [rayleighSpongeCoeff_def, rayleighSpongeCoeff_def, div_self (sub_ne_zero.mpr hz.ne'),
    mul_one, Real.sin_pi_div_two, one_pow, mul_one]
  exact (mul_le_mul_of_nonneg_left (Real.sin_sq_le_one _) hR).trans_eq (mul_one Rmax)
theorem rayleighSpongeCoeff_bounds {Rmax zb zt : ℝ} (hR : 0 ≤ Rmax) (hz : zb < zt) (z : ℝ) :
    0 ≤ rayleighSpongeCoeff Rmax zb zt z ∧ rayleighSpongeCoeff Rmax zb zt z ≤ Rmax :=
  ⟨rayleighSpongeCoeff_nonneg hR zb zt z, rayleighSpongeCoeff_le hR hz z⟩

/-- `rayleighSpongeCoeff` is monotone increasing across $[z_b, z_t]$ for $z_b < z_t$, $0 \le
R_{\max}$. -/
theorem monotoneOn_rayleighSpongeCoeff {Rmax zb zt : ℝ} (hR : 0 ≤ Rmax) (hz : zb < zt) :
    MonotoneOn (rayleighSpongeCoeff Rmax zb zt) (Set.Icc zb zt) := by
  intro z₁ hz₁ z₂ hz₂ hle
  have hzt : 0 < zt - zb := sub_pos.mpr hz
  have hpi2 : 0 ≤ Real.pi / 2 := div_nonneg Real.pi_pos.le (by norm_num)
  let θ : ℝ → ℝ := fun z ↦ (Real.pi / 2) * ((z - zb) / (zt - zb))
  have hθ₁_nonneg : 0 ≤ θ z₁ := mul_nonneg hpi2 (div_nonneg (sub_nonneg.mpr hz₁.1) hzt.le)
  have hθ₂_le : θ z₂ ≤ Real.pi / 2 :=
    (mul_le_mul_of_nonneg_left ((div_le_one hzt).mpr (sub_le_sub_right hz₂.2 zb))
      hpi2).trans_eq (mul_one _)
  have hθ_le : θ z₁ ≤ θ z₂ :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (sub_le_sub_right hle zb) hzt.le) hpi2
  have hsin_nonneg : 0 ≤ Real.sin (θ z₁) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ₁_nonneg
      ((hθ_le.trans hθ₂_le).trans (half_le_self Real.pi_pos.le))
  have hsin_le : Real.sin (θ z₁) ≤ Real.sin (θ z₂) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hθ₂_le hθ_le
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsin_nonneg hsin_le 2) hR

/-- Implicit Rayleigh momentum damping vector $-R_w(z) (\mathbf{k} \cdot \mathbf{u}) \mathbf{k}$. -/
def spongeDampingVec {m : ℕ} (Rmax zb zt : ℝ) (x u : EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  -(rayleighSpongeCoeff Rmax zb zt (x (Fin.last m)) * ⟪verticalUnitVec m, u⟫_ℝ) • verticalUnitVec m
theorem spongeDampingVec_def {m : ℕ} (Rmax zb zt : ℝ) (x u : EuclideanSpace ℝ (Fin (m + 1))) :
    spongeDampingVec Rmax zb zt x u =
      -(rayleighSpongeCoeff Rmax zb zt (x (Fin.last m)) * ⟪verticalUnitVec m, u⟫_ℝ) •
        verticalUnitVec m := by rfl
@[simp, grind =] theorem spongeDampingVec_apply_ne_last {m : ℕ} (Rmax zb zt : ℝ)
    (x u : EuclideanSpace ℝ (Fin (m + 1))) {i : Fin (m + 1)} (hi : i ≠ Fin.last m) :
    spongeDampingVec Rmax zb zt x u i = 0 := by simp [spongeDampingVec, hi]
@[simp, grind =] theorem spongeDampingVec_apply_last {m : ℕ} (Rmax zb zt : ℝ)
    (x u : EuclideanSpace ℝ (Fin (m + 1))) :
    spongeDampingVec Rmax zb zt x u (Fin.last m) =
      -rayleighSpongeCoeff Rmax zb zt (x (Fin.last m)) * u (Fin.last m) := by
  simp [spongeDampingVec]

/-- Rayleigh sponge damping dissipates vertical kinetic energy ($\langle \mathbf{u},
\mathbf{d}_w\rangle \le 0$ for $0 \le R_{\max}$). -/
theorem inner_spongeDampingVec_nonpos {m : ℕ} {Rmax : ℝ} (hR : 0 ≤ Rmax) (zb zt : ℝ)
    (x u : EuclideanSpace ℝ (Fin (m + 1))) :
    ⟪u, spongeDampingVec Rmax zb zt x u⟫_ℝ ≤ 0 := by
  rw [spongeDampingVec_def, inner_smul_right, inner_verticalUnitVec_left,
    inner_verticalUnitVec_right]
  have h1 : 0 ≤ rayleighSpongeCoeff Rmax zb zt (x (Fin.last m)) * u (Fin.last m) ^ 2 :=
    mul_nonneg (rayleighSpongeCoeff_nonneg hR zb zt (x (Fin.last m))) (sq_nonneg _)
  nlinarith

/-- Moist tendency operator augmented by implicit Rayleigh upper-boundary momentum damping. -/
def spongeMoistTendencyOp {m : ℕ} (params : MoistParameters) (ref : ReferenceAtmosphere)
    (Rmax zb zt : ℝ) (pPrime : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (src : EuclideanSpace ℝ (Fin (m + 1)) → MicrophysicsTendency)
    (q : EuclideanSpace ℝ (Fin (m + 1)) → MoistState m)
    (x : EuclideanSpace ℝ (Fin (m + 1))) : MoistState m :=
  { moistTendencyOp params ref pPrime src q x with
    vel := (moistTendencyOp params ref pPrime src q x).vel +
      spongeDampingVec Rmax zb zt x (q x).vel }

/-- Implicit Rayleigh damping leaves the continuity equation untouched, preserving local mass
conservation identically. -/
@[simp, grind =] theorem spongeMoistTendencyOp_ρPrime {m : ℕ} (params : MoistParameters)
    (ref : ReferenceAtmosphere) (Rmax zb zt : ℝ) (pPrime : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (src : EuclideanSpace ℝ (Fin (m + 1)) → MicrophysicsTendency)
    (q : EuclideanSpace ℝ (Fin (m + 1)) → MoistState m) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    (spongeMoistTendencyOp params ref Rmax zb zt pPrime src q x).ρPrime =
      (moistTendencyOp params ref pPrime src q x).ρPrime := by rfl
@[simp, grind =] theorem spongeMoistTendencyOp_vel {m : ℕ} (params : MoistParameters)
    (ref : ReferenceAtmosphere) (Rmax zb zt : ℝ) (pPrime : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (src : EuclideanSpace ℝ (Fin (m + 1)) → MicrophysicsTendency)
    (q : EuclideanSpace ℝ (Fin (m + 1)) → MoistState m) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    (spongeMoistTendencyOp params ref Rmax zb zt pPrime src q x).vel =
      (moistTendencyOp params ref pPrime src q x).vel +
        spongeDampingVec Rmax zb zt x (q x).vel := by rfl
theorem spongeMoistTendencyOp_vel_ne_last {m : ℕ} (params : MoistParameters)
    (ref : ReferenceAtmosphere) (Rmax zb zt : ℝ) (pPrime : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (src : EuclideanSpace ℝ (Fin (m + 1)) → MicrophysicsTendency)
    (q : EuclideanSpace ℝ (Fin (m + 1)) → MoistState m)
    (x : EuclideanSpace ℝ (Fin (m + 1))) {i : Fin (m + 1)} (hi : i ≠ Fin.last m) :
    (spongeMoistTendencyOp params ref Rmax zb zt pPrime src q x).vel i =
      (moistTendencyOp params ref pPrime src q x).vel i := by simp [spongeMoistTendencyOp, hi]
@[simp, grind =] theorem spongeMoistTendencyOp_θvPrime {m : ℕ} (params : MoistParameters)
    (ref : ReferenceAtmosphere) (Rmax zb zt : ℝ) (pPrime : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (src : EuclideanSpace ℝ (Fin (m + 1)) → MicrophysicsTendency)
    (q : EuclideanSpace ℝ (Fin (m + 1)) → MoistState m) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    (spongeMoistTendencyOp params ref Rmax zb zt pPrime src q x).θvPrime =
      (moistTendencyOp params ref pPrime src q x).θvPrime := by rfl
@[simp, grind =] theorem spongeMoistTendencyOp_qvPrime {m : ℕ} (params : MoistParameters)
    (ref : ReferenceAtmosphere) (Rmax zb zt : ℝ) (pPrime : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (src : EuclideanSpace ℝ (Fin (m + 1)) → MicrophysicsTendency)
    (q : EuclideanSpace ℝ (Fin (m + 1)) → MoistState m) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    (spongeMoistTendencyOp params ref Rmax zb zt pPrime src q x).qvPrime =
      (moistTendencyOp params ref pPrime src q x).qvPrime := by rfl
@[simp, grind =] theorem spongeMoistTendencyOp_qc {m : ℕ} (params : MoistParameters)
    (ref : ReferenceAtmosphere) (Rmax zb zt : ℝ) (pPrime : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (src : EuclideanSpace ℝ (Fin (m + 1)) → MicrophysicsTendency)
    (q : EuclideanSpace ℝ (Fin (m + 1)) → MoistState m) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    (spongeMoistTendencyOp params ref Rmax zb zt pPrime src q x).qc =
      (moistTendencyOp params ref pPrime src q x).qc := by rfl
@[simp, grind =] theorem spongeMoistTendencyOp_qr {m : ℕ} (params : MoistParameters)
    (ref : ReferenceAtmosphere) (Rmax zb zt : ℝ) (pPrime : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (src : EuclideanSpace ℝ (Fin (m + 1)) → MicrophysicsTendency)
    (q : EuclideanSpace ℝ (Fin (m + 1)) → MoistState m) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    (spongeMoistTendencyOp params ref Rmax zb zt pPrime src q x).qr =
      (moistTendencyOp params ref pPrime src q x).qr := by rfl

/-! ### 5. Benchmark Initial Perturbations, Diagnostics, and 2D/3D Storm Domains -/

/-- Effective spectral-element grid spacing $\Delta x = h / N$. -/
def spectralGridSize (h : ℝ) (N : ℕ) : ℝ := h / (N : ℝ)
theorem spectralGridSize_def (h : ℝ) (N : ℕ) : spectralGridSize h N = h / (N : ℝ) := by rfl
theorem spectralGridSize_pos {h : ℝ} {N : ℕ} (hh : 0 < h) (hN : 0 < N) :
    0 < spectralGridSize h N := div_pos hh (Nat.cast_pos.mpr hN)

/-- Dimensionless elliptical radial distance
$r(x) = \sqrt{\sum_{i=1}^d ((x_i - x_{c,i}) / r_i)^2}$. -/
def ellipticalRadius {d : ℕ} (xc rAxis : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  √(∑ i : Fin d, ((x i - xc i) / rAxis i) ^ 2)
theorem ellipticalRadius_def {d : ℕ} (xc rAxis : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ellipticalRadius xc rAxis x = √(∑ i : Fin d, ((x i - xc i) / rAxis i) ^ 2) := by rfl
theorem ellipticalRadius_nonneg {d : ℕ} (xc rAxis : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ellipticalRadius xc rAxis x := Real.sqrt_nonneg _
@[simp, grind =] theorem ellipticalRadius_self {d : ℕ} (xc rAxis : Fin d → ℝ) :
    ellipticalRadius xc rAxis (WithLp.toLp 2 xc) = 0 := by simp [ellipticalRadius]

/-- Cosine-squared initial warm thermal bubble perturbation $\theta_0(r)$. -/
def thermalBubble (θc rc r : ℝ) : ℝ :=
  if r < rc then θc * Real.cos (Real.pi * r / 2) ^ 2 else 0
theorem thermalBubble_def (θc rc r : ℝ) :
    thermalBubble θc rc r = if r < rc then θc * Real.cos (Real.pi * r / 2) ^ 2 else 0 := by rfl
theorem thermalBubble_of_le {θc rc r : ℝ} (h : rc ≤ r) : thermalBubble θc rc r = 0 := by
  simp [thermalBubble, not_lt.mpr h]
@[simp, grind =] theorem thermalBubble_zero_radius {θc rc : ℝ} (hrc : 0 < rc) :
    thermalBubble θc rc 0 = θc := by simp [thermalBubble, hrc]

/-- For $\theta_c \ge 0$, `0 ≤ thermalBubble θc rc r ≤ θc`. -/
theorem thermalBubble_bounds {θc : ℝ} (hθc : 0 ≤ θc) (rc r : ℝ) :
    0 ≤ thermalBubble θc rc r ∧ thermalBubble θc rc r ≤ θc := by
  rw [thermalBubble_def]; split_ifs with h
  · exact ⟨mul_nonneg hθc (sq_nonneg _),
      (mul_le_mul_of_nonneg_left (Real.cos_sq_le_one _) hθc).trans_eq (mul_one θc)⟩
  · exact ⟨le_rfl, hθc⟩

/-- At cutoff radius $r_c = 1$, `thermalBubble θc 1` is globally continuous on $\mathbb{R}$. -/
theorem continuous_thermalBubble_one (θc : ℝ) : Continuous (thermalBubble θc 1) := by
  have hEq : thermalBubble θc 1 =
      fun r : ℝ ↦ if r ≤ 1 then θc * Real.cos (Real.pi * r / 2) ^ 2 else 0 := by
    ext r; simp only [thermalBubble]; rcases lt_trichotomy r 1 with hlt | rfl | hgt
    · simp [hlt, hlt.le]
    · simp
    · simp [not_lt.mpr hgt.le, not_le.mpr hgt]
  rw [hEq]
  have hcos : Continuous (fun r : ℝ ↦ θc * Real.cos (Real.pi * r / 2) ^ 2) :=
    continuous_const.mul ((Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).div_const (2 : ℝ))).pow 2)
  refine continuous_if_le continuous_id continuous_const hcos.continuousOn
    continuous_const.continuousOn ?_
  intro r hr; subst hr; simp

/-- Global spatial continuity of `x ↦ thermalBubble θc 1 (ellipticalRadius xc rAxis x)` for
nonzero semi-axes. -/
theorem continuous_thermalBubble_ellipticalRadius {d : ℕ} (θc : ℝ) (xc rAxis : Fin d → ℝ)
    (hr : ∀ i, rAxis i ≠ 0) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      thermalBubble θc 1 (ellipticalRadius xc rAxis x)) := by
  have hsum : ∀ s : Finset (Fin d),
      Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ i ∈ s, ((x i - xc i) / rAxis i) ^ 2) := by
    intro s; induction s using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons i s _ ih =>
      simp_rw [Finset.sum_cons]
      let projI : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ ↦ ℝ) i
      exact (((projI.continuous.sub continuous_const).div
        continuous_const (fun _ ↦ hr i)).pow 2).add ih
  exact (continuous_thermalBubble_one θc).comp (Real.continuous_sqrt.comp (hsum Finset.univ))

/-- Reflection $(x, y, z) \mapsto (x, 2 y_c - y, z)$ across the mid-$x$-$z$ plane $y = y_c$. -/
def supercellMidplaneReflect (yc : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 1 then 2 * yc - x 1 else x i)
theorem supercellMidplaneReflect_def (yc : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    supercellMidplaneReflect yc x =
      WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 1 then 2 * yc - x 1 else x i) := by rfl
@[simp, grind =]
theorem supercellMidplaneReflect_apply_one (yc : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    supercellMidplaneReflect yc x 1 = 2 * yc - x 1 := by simp [supercellMidplaneReflect]
@[simp, grind =] theorem supercellMidplaneReflect_apply_ne_one (yc : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) {i : Fin 3} (hi : i ≠ 1) :
    supercellMidplaneReflect yc x i = x i := by simp [supercellMidplaneReflect, hi]
@[simp, grind =] theorem supercellMidplaneReflect_involutive (yc : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    supercellMidplaneReflect yc (supercellMidplaneReflect yc x) = x := by
  ext i; by_cases hi : i = 1 <;> simp [hi]
theorem ellipticalRadius_supercellMidplaneReflect {xc rAxis : Fin 3 → ℝ} {yc : ℝ}
    (hyc : xc 1 = yc) (x : EuclideanSpace ℝ (Fin 3)) :
    ellipticalRadius xc rAxis (supercellMidplaneReflect yc x) = ellipticalRadius xc rAxis x := by
  rw [ellipticalRadius_def, ellipticalRadius_def]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i = 1
  · subst hi; simp only [supercellMidplaneReflect_apply_one, hyc]
    rw [show 2 * yc - x 1 - yc = -(x 1 - yc) by ring, neg_div, neg_sq]
  · simp [hi]
theorem thermalBubble_supercellMidplaneReflect (θc rc : ℝ) {xc rAxis : Fin 3 → ℝ} {yc : ℝ}
    (hyc : xc 1 = yc) (x : EuclideanSpace ℝ (Fin 3)) :
    thermalBubble θc rc (ellipticalRadius xc rAxis (supercellMidplaneReflect yc x)) =
      thermalBubble θc rc (ellipticalRadius xc rAxis x) := by
  rw [ellipticalRadius_supercellMidplaneReflect hyc]
theorem mem_openBox_supercellMidplaneReflect {a b : Fin 3 → ℝ} {yc : ℝ}
    (hsym : a 1 + b 1 = 2 * yc) (x : EuclideanSpace ℝ (Fin 3)) :
    supercellMidplaneReflect yc x ∈ FiniteElement.openBox a b ↔ x ∈ FiniteElement.openBox a b := by
  simp only [FiniteElement.mem_openBox_iff]; constructor <;> intro hx i
  · by_cases hi : i = 1
    · subst hi; have h1 := hx 1; simp only [supercellMidplaneReflect_apply_one] at h1
      exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
    · simpa [hi] using hx i
  · by_cases hi : i = 1
    · subst hi; have h1 := hx 1; simp only [supercellMidplaneReflect_apply_one]
      exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
    · simpa [hi] using hx i

/-- Random SSP potential temperature perturbation $\theta_{\mathrm{rand}} = \frac{3}{10}
(\theta_0 / \theta_c) U$. -/
def sspRandomPerturbation (θ₀ θc U : ℝ) : ℝ := (3 / 10 : ℝ) * (θ₀ / θc) * U
theorem sspRandomPerturbation_def (θ₀ θc U : ℝ) :
    sspRandomPerturbation θ₀ θc U = (3 / 10 : ℝ) * (θ₀ / θc) * U := by rfl

/-- Uniform bound $-3/10 \le \theta_{\mathrm{rand}} \le 3/10$ for $0 < \theta_c$, $0 \le \theta_0
\le \theta_c$, $U \in [-1, 1]$. -/
theorem sspRandomPerturbation_bounds {θ₀ θc U : ℝ} (hθc : 0 < θc) (hθ₀_nonneg : 0 ≤ θ₀)
    (hθ₀_le : θ₀ ≤ θc) (hU : U ∈ Set.Icc (-1 : ℝ) 1) :
    -(3 / 10 : ℝ) ≤ sspRandomPerturbation θ₀ θc U ∧
      sspRandomPerturbation θ₀ θc U ≤ (3 / 10 : ℝ) := by
  rw [sspRandomPerturbation_def]
  have hratio_nonneg : 0 ≤ θ₀ / θc := div_nonneg hθ₀_nonneg hθc.le
  have hratio_le : θ₀ / θc ≤ 1 := (div_le_one hθc).mpr hθ₀_le
  have ha_nonneg : 0 ≤ (3 / 10 : ℝ) * (θ₀ / θc) := by positivity
  have ha_le : (3 / 10 : ℝ) * (θ₀ / θc) ≤ 3 / 10 := by linarith
  rcases hU with ⟨hU1, hU2⟩
  exact ⟨by linarith [mul_le_mul_of_nonneg_left hU1 ha_nonneg],
    by linarith [mul_le_mul_of_nonneg_left hU2 ha_nonneg]⟩

/-- Domain-averaged kinetic energy per unit volume
$\mathrm{KE} = \left(\int_\Omega \frac{1}{2} \rho |\mathbf{u}|^2 \,\mathrm{d}\Omega\right) /
\int_\Omega \mathrm{d}\Omega$. -/
def avgKineticEnergy {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⨍ x in Ω, (1 / 2 : ℝ) * ρ x * ‖u x‖ ^ 2
theorem avgKineticEnergy_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    avgKineticEnergy Ω ρ u = ⨍ x in Ω, (1 / 2 : ℝ) * ρ x * ‖u x‖ ^ 2 := by rfl

/-- Ratio formula for `avgKineticEnergy` as set integral divided by `MeasureTheory.volume.real Ω`.
-/
theorem avgKineticEnergy_eq_div {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    avgKineticEnergy Ω ρ u =
      (∫ x in Ω, (1 / 2 : ℝ) * ρ x * ‖u x‖ ^ 2) / MeasureTheory.volume.real Ω := by
  rw [avgKineticEnergy_def, MeasureTheory.setAverage_eq, smul_eq_mul, inv_mul_eq_div]
@[simp, grind =] theorem avgKineticEnergy_zero_vel {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) : avgKineticEnergy Ω ρ 0 = 0 := by
  simp [avgKineticEnergy_def]

/-- Nonnegativity of `avgKineticEnergy` on a finite nonzero-volume domain with integrable kinetic
energy density and $\rho \ge 0$. -/
theorem avgKineticEnergy_nonneg {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ₀ : volume Ω ≠ 0) (hΩtop : volume Ω ≠ ⊤)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ∀ x ∈ Ω, 0 ≤ ρ x)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hint : IntegrableOn (fun x ↦ (1 / 2 : ℝ) * ρ x * ‖u x‖ ^ 2) Ω volume) :
    0 ≤ avgKineticEnergy Ω ρ u := by
  rw [avgKineticEnergy_def]
  rcases MeasureTheory.exists_le_setAverage hΩ₀ hΩtop hint with ⟨x, hx, hle⟩
  exact (mul_nonneg (mul_nonneg (by norm_num) (hρ x hx)) (sq_nonneg _)).trans hle

/-- Exact evaluation of `avgKineticEnergy` on `FiniteElement.openBox a b` for uniform fields. -/
theorem avgKineticEnergy_openBox_const {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (ρ₀ : ℝ) (u₀ : EuclideanSpace ℝ (Fin d)) :
    avgKineticEnergy (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d)))
      (fun _ ↦ ρ₀) (fun _ ↦ u₀) = (1 / 2 : ℝ) * ρ₀ * ‖u₀‖ ^ 2 := by
  rw [avgKineticEnergy_def]
  exact MeasureTheory.setAverage_const (FiniteElement.volume_openBox_pos hab).ne'
    (FiniteElement.volume_openBox_ne_top a b) _

/-- Standard moist atmospheric parameters ($g = 9.81$, $\varepsilon = 0.608$, $\nu = 200$). -/
def standardMoistParameters : MoistParameters := ⟨981 / 100, 608 / 1000, 200⟩

/-- 2D squall-line slab $(0, 150\,\mathrm{km}) \times (0, 24\,\mathrm{km})$ in meters (`m = 1`). -/
def squallDomain : Opens (EuclideanSpace ℝ (Fin 2)) :=
  FiniteElement.openBox ![0, 0] ![150000, 24000]

/-- 2D squall-line bubble center $(75\,\mathrm{km}, 2\,\mathrm{km})$ in meters. -/
def squallBubbleCenter : Fin 2 → ℝ := ![75000, 2000]

/-- 2D squall-line bubble semi-axes $(10\,\mathrm{km}, 1.5\,\mathrm{km})$ in meters. -/
def squallBubbleAxes : Fin 2 → ℝ := ![10000, 1500]

/-- 2D squall-line initial prognostic state perturbation (`m = 1`, $\theta_c = 3\,\mathrm{K}$). -/
def squallInitialState (x : EuclideanSpace ℝ (Fin 2)) : MoistState 1 :=
  ⟨0, 0, thermalBubble 3 1 (ellipticalRadius squallBubbleCenter squallBubbleAxes x), 0, 0, 0⟩

/-- Non-degeneracy, peak amplitude $3\,\mathrm{K}$, exterior compact support, and global continuity
of the 2D squall-line benchmark state on `squallDomain`. -/
theorem squallBenchmark_nondegenerate :
    (squallDomain : Set (EuclideanSpace ℝ (Fin 2))).Nonempty ∧
      0 < volume (squallDomain : Set (EuclideanSpace ℝ (Fin 2))) ∧
      WithLp.toLp 2 squallBubbleCenter ∈ squallDomain ∧
      (squallInitialState (WithLp.toLp 2 squallBubbleCenter)).θvPrime = 3 ∧
      (squallInitialState (WithLp.toLp 2 ![10000, 2000])).θvPrime = 0 ∧
      Continuous (fun x ↦ (squallInitialState x).θvPrime) := by
  have hab : ∀ i : Fin 2, (![0, 0] : Fin 2 → ℝ) i < (![150000, 24000] : Fin 2 → ℝ) i := by
    intro i; fin_cases i <;> norm_num
  have haxes : ∀ i : Fin 2, squallBubbleAxes i ≠ 0 := by
    intro i; fin_cases i <;> norm_num [squallBubbleAxes]
  refine ⟨FiniteElement.nonempty_openBox hab, FiniteElement.volume_openBox_pos hab, ?_, ?_, ?_, ?_⟩
  · rw [squallDomain, FiniteElement.mem_openBox_iff]
    intro i; fin_cases i <;> norm_num [squallBubbleCenter]
  · simp [squallInitialState]
  · simp only [squallInitialState]
    refine thermalBubble_of_le ?_; rw [ellipticalRadius_def, Fin.sum_univ_two]
    refine Real.le_sqrt_of_sq_le ?_; norm_num [squallBubbleCenter, squallBubbleAxes]
  · exact continuous_thermalBubble_ellipticalRadius 3 squallBubbleCenter squallBubbleAxes haxes

/-- 3D supercell computational box $(0, 150\,\mathrm{km}) \times (0, 100\,\mathrm{km}) \times
(0, 24\,\mathrm{km})$ in meters (`m = 2`). -/
def supercellDomain : Opens (EuclideanSpace ℝ (Fin 3)) :=
  FiniteElement.openBox ![0, 0, 0] ![150000, 100000, 24000]

/-- 3D supercell bubble center $(75\,\mathrm{km}, 50\,\mathrm{km}, 2\,\mathrm{km})$ in meters. -/
def supercellBubbleCenter : Fin 3 → ℝ := ![75000, 50000, 2000]

/-- 3D supercell bubble semi-axes $(10\,\mathrm{km}, 10\,\mathrm{km}, 2\,\mathrm{km})$ in meters. -/
def supercellBubbleAxes : Fin 3 → ℝ := ![10000, 10000, 2000]

/-- 3D supercell initial prognostic state perturbation (`m = 2`, $\theta_c = 3\,\mathrm{K}$). -/
def supercellInitialState (x : EuclideanSpace ℝ (Fin 3)) : MoistState 2 :=
  ⟨0, 0, thermalBubble 3 1 (ellipticalRadius supercellBubbleCenter supercellBubbleAxes x), 0, 0, 0⟩

/-- Non-degeneracy, peak amplitude $3\,\mathrm{K}$, global continuity, and exact mid-$x$-$z$-plane
reflection symmetry ($y \mapsto 100\,\mathrm{km} - y$) of the 3D supercell benchmark. -/
theorem supercellBenchmark_nondegenerate_and_symmetric :
    (supercellDomain : Set (EuclideanSpace ℝ (Fin 3))).Nonempty ∧
      0 < volume (supercellDomain : Set (EuclideanSpace ℝ (Fin 3))) ∧
      WithLp.toLp 2 supercellBubbleCenter ∈ supercellDomain ∧
      (supercellInitialState (WithLp.toLp 2 supercellBubbleCenter)).θvPrime = 3 ∧
      Continuous (fun x ↦ (supercellInitialState x).θvPrime) ∧
      (∀ x, supercellMidplaneReflect 50000 x ∈ supercellDomain ↔ x ∈ supercellDomain) ∧
      (∀ x, supercellInitialState (supercellMidplaneReflect 50000 x) =
        supercellInitialState x) := by
  have hab : ∀ i : Fin 3,
      (![0, 0, 0] : Fin 3 → ℝ) i < (![150000, 100000, 24000] : Fin 3 → ℝ) i := by
    intro i; fin_cases i <;> norm_num
  have haxes : ∀ i : Fin 3, supercellBubbleAxes i ≠ 0 := by
    intro i; fin_cases i <;> norm_num [supercellBubbleAxes]
  refine ⟨FiniteElement.nonempty_openBox hab, FiniteElement.volume_openBox_pos hab,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [supercellDomain, FiniteElement.mem_openBox_iff]
    intro i; fin_cases i <;> norm_num [supercellBubbleCenter]
  · simp [supercellInitialState]
  · exact continuous_thermalBubble_ellipticalRadius 3 supercellBubbleCenter supercellBubbleAxes
      haxes
  · intro x; exact mem_openBox_supercellMidplaneReflect (by norm_num) x
  · intro x; ext <;> simp only [supercellInitialState]
    exact thermalBubble_supercellMidplaneReflect 3 1 (by rfl) x

end Papers.arxiv_2407_05927
