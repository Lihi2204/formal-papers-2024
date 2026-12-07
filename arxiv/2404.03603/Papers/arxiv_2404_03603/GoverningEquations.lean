module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nour-eddine Toutlini, Abdelaziz Beljadid, and
   Azzeddine Soulaïmani, "A semi-implicit second-order temporal scheme for solving the pressure
   head-based form of Richards' and advection-dispersion equations", arXiv:2404.03603 (v3),
   https://arxiv.org/abs/2404.03603. Dedicated to the public domain (2024) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03603.Constitutive
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Governing PDEs and Semi-Discrete Galerkin Formulation

Formalization of the mixed, pressure-head ($\Psi$-based), moisture-content ($\theta$-based), and
saturation-based forms of Richards' equation, Darcy flux, the conservative advection-dispersion
equation (ADE), their exact analytical equivalences, the continuous weak formulation on $H^1_0$,
inhomogeneous Dirichlet boundary lifts, simplicial mesh diameter, and the semi-discrete linear
Galerkin finite element formulation from Toutlini, Beljadid, and Soulaïmani (`arXiv:2404.03603v3`).

## Main declarations

- **Differential operators & Darcy flux**: `spatialGrad`, `spatialDiv`, `timeDeriv`,
  `matMulVecEuclidean`, `darcyFlux`, `spatialGrad_coord`.
- **Richards PDE residuals & equivalences**: `richardsMixedResidual`, `richardsHeadResidual`,
  `richardsMoistureResidual`, `richardsSaturationResidual`,
  `richardsMixedResidual_eq_richardsHeadResidual`,
  `richardsMixedResidual_eq_richardsHeadResidual_vg`,
  `richardsMixedResidual_eq_richardsHeadResidual_gardner`,
  `richardsMixedResidual_eq_richardsSaturationResidual`,
  `vgUnsatDiffusivity_smul_spatialGrad_eq`,
  `richardsMixedResidual_eq_richardsMoistureResidual_vg`.
- **Advection-dispersion PDE**: `advectionDispersionResidual`,
  `advectionDispersionResidual_eq_nonconservative_of_continuity`.
- **Weak & semi-discrete formulations**: `weakRichardsForm`, `weakADEForm`,
  `weakRichardsForm_dirichletLift`, `weakADEForm_dirichletLift`, `SimplicialTriangulation`,
  `SimplicialTriangulation.meshSize`, `semiDiscreteGalerkinSystem`.

## Source correspondence

- `Docts/ARichards_equation.tex` (Eqs. (2.1)–(2.3), lines 23–24):
  `darcyFlux`, `richardsMixedResidual`, `richardsHeadResidual`, `richardsMoistureResidual`,
  `richardsMixedResidual_eq_richardsHeadResidual`,
  `richardsMixedResidual_eq_richardsMoistureResidual_vg`.
- `Docts/ADE.tex` (Eq. (2.4)): `advectionDispersionResidual`,
  `advectionDispersionResidual_eq_nonconservative_of_continuity`.
- `Docts/weak_form.tex` (Eq. (3.1), line 8, Eq. (3.2), Eq. (3.4), Eq. (3.5), Eq. (3.6)):
  `richardsSaturationResidual`, `richardsMixedResidual_eq_richardsSaturationResidual`,
  `weakRichardsForm`, `weakADEForm`, `weakRichardsForm_dirichletLift`,
  `weakADEForm_dirichletLift`, `SimplicialTriangulation`, `SimplicialTriangulation.meshSize`,
  `semiDiscreteGalerkinSystem`.
-/

public section

namespace Papers.arxiv_2404_03603

open Filter MeasureTheory Topology
open scoped Matrix

/-! ### Part 1: Spatial Differential Operators and Darcy Flux -/

section DifferentialOperators

/-- Spatial gradient $\nabla u(\mathbf{x}) \in \mathbb{R}^d$ formed from partial Fréchet
derivatives along the standard basis vectors of `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def spatialGrad {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ fderiv ℝ u x (EuclideanSpace.single i 1)

/-- Definitional unfolding of `spatialGrad`. -/
lemma spatialGrad_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialGrad u x =
      (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ fderiv ℝ u x (EuclideanSpace.single i 1) := by rfl

/-- Coordinate evaluation of `spatialGrad u x`. -/
@[simp, grind =]
lemma spatialGrad_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    spatialGrad u x i = fderiv ℝ u x (EuclideanSpace.single i 1) := by rfl

/-- Spatial divergence $\nabla \cdot \mathbf{F}(\mathbf{x}) = \sum_{i=1}^d \partial_{x_i} F_i$
of a vector field on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def spatialDiv {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1)

/-- Definitional unfolding of `spatialDiv`. -/
lemma spatialDiv_def {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialDiv F x = ∑ i : Fin d, fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1) := by rfl

/-- Partial time derivative $\partial_t u(t, \mathbf{x})$ of a time-dependent scalar field. -/
noncomputable def timeDeriv {α : Type*} (u : ℝ → α → ℝ) (t : ℝ) (x : α) : ℝ :=
  deriv (fun s ↦ u s x) t

/-- Definitional unfolding of `timeDeriv`. -/
lemma timeDeriv_def {α : Type*} (u : ℝ → α → ℝ) (t : ℝ) (x : α) :
    timeDeriv u t x = deriv (fun s ↦ u s x) t := by rfl

/-- Matrix-vector multiplication $D \xi$ on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def matMulVecEuclidean {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm (D *ᵥ ⇑ξ)

/-- Definitional unfolding of `matMulVecEuclidean`. -/
lemma matMulVecEuclidean_def {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    matMulVecEuclidean D ξ = (WithLp.equiv 2 (Fin d → ℝ)).symm (D *ᵥ ⇑ξ) := by rfl

/-- Coordinate evaluation of `matMulVecEuclidean`. -/
@[simp, grind =]
lemma matMulVecEuclidean_apply {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    matMulVecEuclidean D ξ i = (D *ᵥ ⇑ξ) i := by rfl

/-- The spatial gradient of the coordinate projection $\mathbf{x} \mapsto x_{z_{\mathrm{idx}}}$ is
the unit vertical basis vector $\mathbf{e}_{z_{\mathrm{idx}}}$. -/
theorem spatialGrad_coord {d : ℕ} (zIdx : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    spatialGrad (fun y : EuclideanSpace ℝ (Fin d) ↦ y zIdx) x =
      EuclideanSpace.single zIdx 1 := by
  ext i
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj zIdx).comp
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearMap
  have hproj : (fun y : EuclideanSpace ℝ (Fin d) ↦ y zIdx) = ⇑L := rfl
  rw [spatialGrad_apply, hproj, L.fderiv]
  simp [L, EuclideanSpace.single, Pi.single_apply, eq_comm]

/-- Volumetric Darcy water flux $\mathbf{q} = -K(\mathbf{x})\nabla(\Psi + z)$ with vertical
coordinate index `zIdx`. -/
noncomputable def darcyFlux {d : ℕ} (K : EuclideanSpace ℝ (Fin d) → ℝ) (zIdx : Fin d)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (-K x) • (spatialGrad ψ x + EuclideanSpace.single zIdx 1)

/-- Definitional unfolding of `darcyFlux`. -/
lemma darcyFlux_def {d : ℕ} (K : EuclideanSpace ℝ (Fin d) → ℝ) (zIdx : Fin d)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    darcyFlux K zIdx ψ x = (-K x) • (spatialGrad ψ x + EuclideanSpace.single zIdx 1) := by rfl

/-- Linearity of `spatialGrad` under scalar addition. -/
lemma spatialGrad_add {d : ℕ} {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) :
    spatialGrad (fun y ↦ u y + v y) x = spatialGrad u x + spatialGrad v x := by
  ext i
  have hsum : (fun y ↦ u y + v y) = u + v := rfl
  rw [spatialGrad_apply, hsum, fderiv_add hu hv]
  simp [spatialGrad_apply]

/-- Chain rule for `spatialGrad (f ∘ u) x`. -/
lemma spatialGrad_comp {d : ℕ} {f : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {df : ℝ} (hf : HasDerivAt f df (u x))
    (hu : DifferentiableAt ℝ u x) :
    spatialGrad (fun y ↦ f (u y)) x = df • spatialGrad u x := by
  ext i
  have hcomp : HasFDerivAt (fun y ↦ f (u y))
      ((ContinuousLinearMap.toSpanSingleton ℝ df).comp (fderiv ℝ u x)) x :=
    hf.hasFDerivAt.comp x hu.hasFDerivAt
  rw [spatialGrad_apply, hcomp.fderiv]
  simp [spatialGrad_apply, mul_comm]

/-- Chain rule for `timeDeriv (fun s x ↦ f (u s x)) t x`. -/
lemma timeDeriv_comp {α : Type*} {f : ℝ → ℝ} {u : ℝ → α → ℝ} {t : ℝ} {x : α} {df : ℝ}
    (hf : HasDerivAt f df (u t x)) (hu : DifferentiableAt ℝ (fun s ↦ u s x) t) :
    timeDeriv (fun s y ↦ f (u s y)) t x = df * timeDeriv u t x := by
  rw [timeDeriv_def, timeDeriv_def]
  exact (hf.comp t hu.hasDerivAt).deriv

end DifferentialOperators

/-! ### Part 2: Richards' Equation Forms and Exact Equivalences -/

section RichardsEquations

/-- Mixed-form Richards PDE residual
$\partial_t \theta - \nabla \cdot [K(\mathbf{x}, \Psi)\nabla(\Psi + z)] - s(\Psi)$. -/
noncomputable def richardsMixedResidual {d : ℕ}
    (θ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (K : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (zIdx : Fin d) (s : ℝ → ℝ)
    (ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  timeDeriv θ t x -
    (spatialDiv (fun y ↦ K y (ψ t y) • (spatialGrad (ψ t) y + EuclideanSpace.single zIdx 1)) x +
      s (ψ t x))

/-- Pressure-head ($\Psi$-based) Richards PDE residual
$C(\Psi)\partial_t \Psi - \nabla \cdot [K(\mathbf{x}, \Psi)\nabla(\Psi + z)] - s(\Psi)$. -/
noncomputable def richardsHeadResidual {d : ℕ} (C : ℝ → ℝ)
    (K : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (zIdx : Fin d) (s : ℝ → ℝ)
    (ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  C (ψ t x) * timeDeriv ψ t x -
    (spatialDiv (fun y ↦ K y (ψ t y) • (spatialGrad (ψ t) y + EuclideanSpace.single zIdx 1)) x +
      s (ψ t x))

/-- Moisture-content ($\theta$-based) Richards PDE residual
$\partial_t \theta - \nabla \cdot [D(\theta)\nabla\theta] - \partial_z K(\mathbf{x}, \theta) -
s(\theta)$. -/
noncomputable def richardsMoistureResidual {d : ℕ} (D : ℝ → ℝ)
    (Kθ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (zIdx : Fin d) (s : ℝ → ℝ)
    (θ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  timeDeriv θ t x -
    (spatialDiv (fun y ↦ D (θ t y) • spatialGrad (θ t) y) x +
      fderiv ℝ (fun y ↦ Kθ y (θ t y)) x (EuclideanSpace.single zIdx 1) + s (θ t x))

/-- Definitional unfolding of `richardsMoistureResidual`. -/
lemma richardsMoistureResidual_def {d : ℕ} (D : ℝ → ℝ)
    (Kθ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (zIdx : Fin d) (s : ℝ → ℝ)
    (θ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    richardsMoistureResidual D Kθ zIdx s θ t x =
      timeDeriv θ t x -
        (spatialDiv (fun y ↦ D (θ t y) • spatialGrad (θ t) y) x +
          fderiv ℝ (fun y ↦ Kθ y (θ t y)) x (EuclideanSpace.single zIdx 1) + s (θ t x)) := by
  rfl

/-- Saturation-based mixed Richards PDE residual without source term
$\phi \partial_t S - \nabla \cdot [K(\mathbf{x}, \Psi)\nabla(\Psi + z)]$. -/
noncomputable def richardsSaturationResidual {d : ℕ} (φ : ℝ)
    (K : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (zIdx : Fin d)
    (S ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  φ * timeDeriv S t x -
    spatialDiv (fun y ↦ K y (ψ t y) • (spatialGrad (ψ t) y + EuclideanSpace.single zIdx 1)) x

/-- Exact identity between the mixed-form and $\Psi$-based Richards residuals when
$\theta(t, \mathbf{x}) = \theta_{\mathrm{law}}(\Psi(t, \mathbf{x}))$ with derivative
$C(\Psi)$. -/
theorem richardsMixedResidual_eq_richardsHeadResidual {d : ℕ}
    {θLaw C : ℝ → ℝ} {K : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {zIdx : Fin d} {s : ℝ → ℝ}
    {ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hLaw : HasDerivAt θLaw (C (ψ t x)) (ψ t x))
    (hψ : DifferentiableAt ℝ (fun r ↦ ψ r x) t) :
    richardsMixedResidual (fun r y ↦ θLaw (ψ r y)) K zIdx s ψ t x =
      richardsHeadResidual C K zIdx s ψ t x := by
  rw [richardsMixedResidual, richardsHeadResidual, timeDeriv_comp hLaw hψ]

/-- Specialization of `richardsMixedResidual_eq_richardsHeadResidual` to the van Genuchten
retention law `vgWaterContent` and specific moisture capacity `vgMoistureCapacity`. -/
theorem richardsMixedResidual_eq_richardsHeadResidual_vg {d : ℕ}
    {p : VanGenuchtenParams} (hp : p.IsPhysical)
    (K : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (zIdx : Fin d) (s : ℝ → ℝ)
    {ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hψ : DifferentiableAt ℝ (fun r ↦ ψ r x) t) :
    richardsMixedResidual (fun r y ↦ vgWaterContent p (ψ r y)) K zIdx s ψ t x =
      richardsHeadResidual (vgMoistureCapacity p) K zIdx s ψ t x :=
  richardsMixedResidual_eq_richardsHeadResidual (hasDerivAt_vgWaterContent hp (ψ t x)) hψ

private lemma hasDerivAt_waterContentOfSaturation (p : PorousMediumSoil) (S : ℝ) :
    HasDerivAt p.waterContentOfSaturation p.porosity S := by
  have h1 : HasDerivAt (fun r : ℝ ↦ p.porosity * r) (p.porosity * 1) S :=
    (hasDerivAt_id S).const_mul p.porosity
  have h2 : HasDerivAt (fun _ : ℝ ↦ p.thetaR) 0 S := hasDerivAt_const S p.thetaR
  have h3 : HasDerivAt (fun r : ℝ ↦ p.porosity * r + p.thetaR) (p.porosity * 1 + 0) S :=
    HasDerivAt.add h1 h2
  have h4 : HasDerivAt p.waterContentOfSaturation (p.porosity * 1 + 0) S :=
    h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ by
      rw [PorousMediumSoil.waterContentOfSaturation_def]; ring)
  exact HasDerivAt.congr_deriv h4 (by ring)

/-- Specialization of `richardsMixedResidual_eq_richardsHeadResidual` to the Gardner retention
law. -/
theorem richardsMixedResidual_eq_richardsHeadResidual_gardner {d : ℕ}
    (p : PorousMediumSoil)
    (K : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (zIdx : Fin d) (s : ℝ → ℝ)
    {ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hψ : DifferentiableAt ℝ (fun r ↦ ψ r x) t) :
    richardsMixedResidual
        (fun r y ↦ p.waterContentOfSaturation (gardnerSaturation p.alphaV (ψ r y)))
        K zIdx s ψ t x =
      richardsHeadResidual
        (fun h ↦ p.porosity * gardnerSpecificSatDeriv p.alphaV h) K zIdx s ψ t x := by
  let θLaw : ℝ → ℝ := fun h ↦ p.waterContentOfSaturation (gardnerSaturation p.alphaV h)
  let C : ℝ → ℝ := fun h ↦ p.porosity * gardnerSpecificSatDeriv p.alphaV h
  have hcomp : HasDerivAt θLaw (C (ψ t x)) (ψ t x) :=
    (hasDerivAt_waterContentOfSaturation p _).comp (ψ t x)
      (hasDerivAt_gardnerSaturation p.alphaV (ψ t x))
  exact richardsMixedResidual_eq_richardsHeadResidual (θLaw := θLaw) (C := C) hcomp hψ

/-- Exact equivalence between the source-free mixed Richards residual and the saturation-based
residual under $\theta = \theta_r + \phi S$. -/
theorem richardsMixedResidual_eq_richardsSaturationResidual {d : ℕ}
    (p : PorousMediumSoil) (K : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (zIdx : Fin d)
    {S ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hS : DifferentiableAt ℝ (fun r ↦ S r x) t) :
    richardsMixedResidual (fun r y ↦ p.waterContentOfSaturation (S r y)) K zIdx (fun _ ↦ 0) ψ t x =
      richardsSaturationResidual p.porosity K zIdx S ψ t x := by
  rw [richardsMixedResidual, richardsSaturationResidual,
    timeDeriv_comp (hasDerivAt_waterContentOfSaturation p (S t x)) hS]; ring

/-- In the unsaturated regime $\Psi(\mathbf{x}) < 0$ for physical van Genuchten parameters, the
diffusive flux $D(\theta(\Psi))\nabla(\theta(\Psi))$ equals $K(\Psi)\nabla\Psi$. -/
theorem vgUnsatDiffusivity_smul_spatialGrad_eq {d : ℕ}
    {p : VanGenuchtenParams} (hp : p.IsPhysical)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hψ_diff : DifferentiableAt ℝ ψ x) (hψ_neg : ψ x < 0) :
    vgUnsatDiffusivity p (vgWaterContent p (ψ x)) •
        spatialGrad (fun y ↦ vgWaterContent p (ψ y)) x =
      vgUnsatCond p (ψ x) • spatialGrad ψ x := by
  rw [spatialGrad_comp (hasDerivAt_vgWaterContent hp (ψ x)) hψ_diff, smul_smul,
    vgUnsatDiffusivity_mul_vgMoistureCapacity_eq hp hψ_neg]

/-- Exact equivalence between the mixed-form Richards residual and the $\theta$-based diffusivity
residual in the unsaturated regime $\Psi(t, \mathbf{x}) < 0$ for homogeneous physical van Genuchten
soils, where $K_\theta(\theta) = K(\Psi(\theta))$ and $s_\theta(\theta) = s(\Psi(\theta))$. -/
theorem richardsMixedResidual_eq_richardsMoistureResidual_vg {d : ℕ}
    {p : VanGenuchtenParams} (hp : p.IsPhysical) (zIdx : Fin d) (s : ℝ → ℝ)
    {ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hψ_neg : ∀ᶠ y in 𝓝 x, ψ t y < 0)
    (hψ_diff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (ψ t) y)
    (hflux_diff : ∀ i : Fin d,
      DifferentiableAt ℝ (fun y ↦ vgUnsatCond p (ψ t y) * spatialGrad (ψ t) y i) x)
    (hcond_diff : DifferentiableAt ℝ (fun y ↦ vgUnsatCond p (ψ t y)) x) :
    richardsMixedResidual (fun r y ↦ vgWaterContent p (ψ r y))
        (fun _ h ↦ vgUnsatCond p h) zIdx s ψ t x =
      richardsMoistureResidual (vgUnsatDiffusivity p)
        (fun _ θ ↦ vgUnsatCond p (vgInverseHead p θ)) zIdx
        (fun θ ↦ s (vgInverseHead p θ))
        (fun r y ↦ vgWaterContent p (ψ r y)) t x := by
  rw [richardsMixedResidual, richardsMoistureResidual]
  have hψx_neg : ψ t x < 0 := hψ_neg.self_of_nhds
  have hs_eq : s (vgInverseHead p (vgWaterContent p (ψ t x))) = s (ψ t x) := by
    rw [vgInverseHead_vgWaterContent hp hψx_neg.le]
  have hcond_eq : (fun y ↦ vgUnsatCond p (vgInverseHead p (vgWaterContent p (ψ t y)))) =ᶠ[𝓝 x]
      fun y ↦ vgUnsatCond p (ψ t y) :=
    hψ_neg.mono fun y hy ↦ by dsimp only; rw [vgInverseHead_vgWaterContent hp hy.le]
  have hdiv : spatialDiv (fun y ↦ vgUnsatCond p (ψ t y) •
        (spatialGrad (ψ t) y + EuclideanSpace.single zIdx 1)) x =
      spatialDiv (fun y ↦ vgUnsatDiffusivity p (vgWaterContent p (ψ t y)) •
          spatialGrad (fun w ↦ vgWaterContent p (ψ t w)) y) x +
        fderiv ℝ (fun y ↦ vgUnsatCond p (vgInverseHead p (vgWaterContent p (ψ t y)))) x
          (EuclideanSpace.single zIdx 1) := by
    rw [spatialDiv_def, spatialDiv_def, hcond_eq.fderiv_eq]
    have hterm : ∀ i : Fin d,
        fderiv ℝ (fun y ↦ (vgUnsatCond p (ψ t y) •
          (spatialGrad (ψ t) y + EuclideanSpace.single zIdx 1)).ofLp i) x
          (EuclideanSpace.single i 1) =
        fderiv ℝ (fun y ↦ (vgUnsatDiffusivity p (vgWaterContent p (ψ t y)) •
          spatialGrad (fun w ↦ vgWaterContent p (ψ t w)) y).ofLp i) x
          (EuclideanSpace.single i 1) +
        if i = zIdx then
          fderiv ℝ (fun y ↦ vgUnsatCond p (ψ t y)) x (EuclideanSpace.single zIdx 1)
        else 0 := by
      intro i
      have h1 : (fun y ↦ (vgUnsatDiffusivity p (vgWaterContent p (ψ t y)) •
            spatialGrad (fun w ↦ vgWaterContent p (ψ t w)) y).ofLp i) =ᶠ[𝓝 x]
          fun y ↦ vgUnsatCond p (ψ t y) * spatialGrad (ψ t) y i := by
        filter_upwards [hψ_diff, hψ_neg] with y hy_diff hy_neg
        have hg := congr_fun
          (congr_arg WithLp.ofLp
            (vgUnsatDiffusivity_smul_spatialGrad_eq hp hy_diff hy_neg)) i
        simpa using hg
      by_cases hi : i = zIdx
      · subst hi
        have htot : (fun y ↦ (vgUnsatCond p (ψ t y) •
              (spatialGrad (ψ t) y + EuclideanSpace.single i 1)).ofLp i) =
            (fun y ↦ vgUnsatCond p (ψ t y) * spatialGrad (ψ t) y i) +
              (fun y ↦ vgUnsatCond p (ψ t y)) := by
          ext y
          simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, EuclideanSpace.single,
            PiLp.single_apply, ↓reduceIte, Pi.add_apply]
          ring
        rw [htot, h1.fderiv_eq, fderiv_add (hflux_diff i) hcond_diff]
        simp
      · have htot : (fun y ↦ (vgUnsatCond p (ψ t y) •
              (spatialGrad (ψ t) y + EuclideanSpace.single zIdx 1)).ofLp i) =
            fun y ↦ vgUnsatCond p (ψ t y) * spatialGrad (ψ t) y i := by
          ext y
          simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, EuclideanSpace.single,
            PiLp.single_apply, hi, ↓reduceIte, add_zero]
        rw [htot, h1.fderiv_eq]
        simp only [hi, ↓reduceIte, add_zero]
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hdiv, hs_eq]

end RichardsEquations

/-! ### Part 3: Conservative Advection-Dispersion Equation -/

section AdvectionDispersion

/-- Conservative advection-dispersion PDE residual
$\partial_t(\theta c) - \nabla \cdot [\theta \mathbf{D} \nabla c - c \mathbf{q}]$. -/
noncomputable def advectionDispersionResidual {d : ℕ}
    (θ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (c : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  timeDeriv (fun r y ↦ θ r y * c r y) t x -
    spatialDiv (fun y ↦
      θ t y • matMulVecEuclidean (D t y) (spatialGrad (c t) y) - c t y • q t y) x

/-- Product-rule expansion of `advectionDispersionResidual`: when the water mass-balance
continuity equation $\partial_t \theta + \nabla \cdot \mathbf{q} = 0$ holds, the conservative
ADE residual simplifies to the non-conservative transport form
$\theta \partial_t c + \mathbf{q} \cdot \nabla c - \nabla \cdot (\theta \mathbf{D} \nabla c)$. -/
theorem advectionDispersionResidual_eq_nonconservative_of_continuity {d : ℕ}
    {θ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {D : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hθt : DifferentiableAt ℝ (fun r ↦ θ r x) t)
    (hct : DifferentiableAt ℝ (fun r ↦ c r x) t)
    (hcx : DifferentiableAt ℝ (c t) x)
    (hdisp : ∀ i : Fin d, DifferentiableAt ℝ
      (fun y ↦ (θ t y • matMulVecEuclidean (D t y) (spatialGrad (c t) y)) i) x)
    (hqx : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ q t y i) x)
    (hcont : timeDeriv θ t x + spatialDiv (q t) x = 0) :
    advectionDispersionResidual θ D q c t x =
      θ t x * timeDeriv c t x + (∑ i : Fin d, q t x i * spatialGrad (c t) x i) -
        spatialDiv (fun y ↦ θ t y • matMulVecEuclidean (D t y) (spatialGrad (c t) y)) x := by
  have ht_prod : timeDeriv (fun r y ↦ θ r y * c r y) t x =
      timeDeriv θ t x * c t x + θ t x * timeDeriv c t x := by
    rw [timeDeriv_def, timeDeriv_def, timeDeriv_def]
    exact deriv_mul hθt hct
  have hdiv_split :
      spatialDiv (fun y ↦
        θ t y • matMulVecEuclidean (D t y) (spatialGrad (c t) y) - c t y • q t y) x =
      spatialDiv (fun y ↦ θ t y • matMulVecEuclidean (D t y) (spatialGrad (c t) y)) x -
        ((∑ i : Fin d, q t x i * spatialGrad (c t) x i) + c t x * spatialDiv (q t) x) := by
    rw [spatialDiv_def, spatialDiv_def, spatialDiv_def, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsub_i :
        (fun y ↦ (θ t y • matMulVecEuclidean (D t y) (spatialGrad (c t) y) - c t y • q t y) i) =
        (fun y ↦ (θ t y • matMulVecEuclidean (D t y) (spatialGrad (c t) y)) i) -
          (fun y ↦ c t y * q t y i) := by
      ext y; simp
    have hmul_i : DifferentiableAt ℝ (fun y ↦ c t y * q t y i) x := hcx.mul (hqx i)
    rw [hsub_i, fderiv_sub (hdisp i) hmul_i]
    simp only [sub_apply]
    have hmul_eq : (fun y ↦ c t y * (q t y).ofLp i) = c t * (fun y ↦ (q t y).ofLp i) := rfl
    have hprod_i : fderiv ℝ (c t * fun y ↦ (q t y).ofLp i) x =
        c t x • fderiv ℝ (fun y ↦ (q t y).ofLp i) x + (q t x).ofLp i • fderiv ℝ (c t) x :=
      fderiv_mul hcx (hqx i)
    rw [hmul_eq, hprod_i]
    simp only [add_apply, smul_apply, smul_eq_mul, spatialGrad_apply]
    ring
  rw [advectionDispersionResidual, ht_prod, hdiv_split]
  linear_combination c t x * hcont

end AdvectionDispersion

/-! ### Part 4: Continuous Weak Form and Semi-Discrete Galerkin Formulation -/

section WeakFormulations

/-- Continuous weak residual of the saturation-based Richards equation on $\Omega$ with boundary
flux $q_w$ on $\Gamma$, tested against $v \in H^1_0(\Omega)$. -/
noncomputable def weakRichardsForm {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ μΓ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω Γ : Set (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (K : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (zIdx : Fin d)
    (dSdt ψ qw v : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∫ x in Ω, φ x * dSdt x * v x ∂μ) +
    (∫ x in Ω, ∑ i : Fin d,
      (K x (ψ x) * (spatialGrad ψ x i + (EuclideanSpace.single zIdx 1) i)) *
        spatialGrad v x i ∂μ) +
    ∫ x in Γ, qw x * v x ∂μΓ

/-- Definitional unfolding of `weakRichardsForm`. -/
lemma weakRichardsForm_def {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ μΓ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω Γ : Set (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (K : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (zIdx : Fin d)
    (dSdt ψ qw v : EuclideanSpace ℝ (Fin d) → ℝ) :
    weakRichardsForm μ μΓ Ω Γ φ K zIdx dSdt ψ qw v =
      (∫ x in Ω, φ x * dSdt x * v x ∂μ) +
        (∫ x in Ω, ∑ i : Fin d,
          (K x (ψ x) * (spatialGrad ψ x i + (EuclideanSpace.single zIdx 1) i)) *
            spatialGrad v x i ∂μ) +
        ∫ x in Γ, qw x * v x ∂μΓ := by rfl

/-- Continuous weak residual of the conservative advection-dispersion equation on $\Omega$ with
boundary solute flux $q_c$ on $\Gamma$, tested against $v \in H^1_0(\Omega)$. -/
noncomputable def weakADEForm {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ μΓ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω Γ : Set (EuclideanSpace ℝ (Fin d)))
    (dθcdt θ : EuclideanSpace ℝ (Fin d) → ℝ)
    (D : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (c qc v : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∫ x in Ω, dθcdt x * v x ∂μ) +
    (∫ x in Ω, ∑ i : Fin d,
      (θ x * matMulVecEuclidean (D x) (spatialGrad c x) i - c x * q x i) *
        spatialGrad v x i ∂μ) +
    ∫ x in Γ, qc x * v x ∂μΓ

/-- Definitional unfolding of `weakADEForm`. -/
lemma weakADEForm_def {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ μΓ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω Γ : Set (EuclideanSpace ℝ (Fin d)))
    (dθcdt θ : EuclideanSpace ℝ (Fin d) → ℝ)
    (D : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (c qc v : EuclideanSpace ℝ (Fin d) → ℝ) :
    weakADEForm μ μΓ Ω Γ dθcdt θ D q c qc v =
      (∫ x in Ω, dθcdt x * v x ∂μ) +
        (∫ x in Ω, ∑ i : Fin d,
          (θ x * matMulVecEuclidean (D x) (spatialGrad c x) i - c x * q x i) *
            spatialGrad v x i ∂μ) +
        ∫ x in Γ, qc x * v x ∂μΓ := by rfl

/-- Inhomogeneous Dirichlet boundary lift for Richards' equation: decomposing $S = S_0 + S_D$
splits the time-derivative load into the homogeneous unknown $S_0 \in H^1_0(\Omega)$ and the
boundary lift $S_D$. -/
theorem weakRichardsForm_dirichletLift {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ μΓ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω Γ : Set (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (K : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (zIdx : Fin d)
    (dS0dt dSDdt ψ qw v : EuclideanSpace ℝ (Fin d) → ℝ)
    (h0 : IntegrableOn (fun x ↦ φ x * dS0dt x * v x) Ω μ)
    (hD : IntegrableOn (fun x ↦ φ x * dSDdt x * v x) Ω μ) :
    weakRichardsForm μ μΓ Ω Γ φ K zIdx (fun x ↦ dS0dt x + dSDdt x) ψ qw v =
      weakRichardsForm μ μΓ Ω Γ φ K zIdx dS0dt ψ qw v +
        ∫ x in Ω, φ x * dSDdt x * v x ∂μ := by
  have heq : (fun x ↦ φ x * (dS0dt x + dSDdt x) * v x) =
      fun x ↦ φ x * dS0dt x * v x + φ x * dSDdt x * v x := by
    ext x; ring
  rw [weakRichardsForm, weakRichardsForm, heq, integral_add h0 hD]; ring

/-- Inhomogeneous Dirichlet boundary lift for the advection-dispersion equation: decomposing
$c = c_0 + c_D$ splits the linear transport operator on $c_0 \in H^1_0(\Omega)$ from the
known boundary-lift source term involving $c_D$. -/
theorem weakADEForm_dirichletLift {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ μΓ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω Γ : Set (EuclideanSpace ℝ (Fin d)))
    (dθcdt θ : EuclideanSpace ℝ (Fin d) → ℝ)
    (D : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (c0 cD qc v : EuclideanSpace ℝ (Fin d) → ℝ)
    (hc0 : ∀ x, DifferentiableAt ℝ c0 x)
    (hcD : ∀ x, DifferentiableAt ℝ cD x)
    (h0 : IntegrableOn (fun x ↦ ∑ i : Fin d,
      (θ x * matMulVecEuclidean (D x) (spatialGrad c0 x) i - c0 x * q x i) *
        spatialGrad v x i) Ω μ)
    (hD : IntegrableOn (fun x ↦ ∑ i : Fin d,
      (θ x * matMulVecEuclidean (D x) (spatialGrad cD x) i - cD x * q x i) *
        spatialGrad v x i) Ω μ) :
    weakADEForm μ μΓ Ω Γ dθcdt θ D q (fun x ↦ c0 x + cD x) qc v =
      weakADEForm μ μΓ Ω Γ dθcdt θ D q c0 qc v +
        ∫ x in Ω, ∑ i : Fin d,
          (θ x * matMulVecEuclidean (D x) (spatialGrad cD x) i - cD x * q x i) *
            spatialGrad v x i ∂μ := by
  have hflux :
      (fun x ↦ ∑ i : Fin d,
        (θ x * matMulVecEuclidean (D x) (spatialGrad (fun y ↦ c0 y + cD y) x) i -
          (c0 x + cD x) * q x i) * spatialGrad v x i) =
      fun x ↦
        (∑ i : Fin d,
          (θ x * matMulVecEuclidean (D x) (spatialGrad c0 x) i - c0 x * q x i) *
            spatialGrad v x i) +
        (∑ i : Fin d,
          (θ x * matMulVecEuclidean (D x) (spatialGrad cD x) i - cD x * q x i) *
            spatialGrad v x i) := by
    ext x
    rw [spatialGrad_add (hc0 x) (hcD x), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmat : matMulVecEuclidean (D x) (spatialGrad c0 x + spatialGrad cD x) i =
        matMulVecEuclidean (D x) (spatialGrad c0 x) i +
          matMulVecEuclidean (D x) (spatialGrad cD x) i := by
      simp only [matMulVecEuclidean_apply]
      exact congr_fun (Matrix.mulVec_add (D x) (⇑(spatialGrad c0 x)) (⇑(spatialGrad cD x))) i
    rw [hmat]; ring
  rw [weakADEForm, weakADEForm, hflux, integral_add h0 hD]; ring

/-- Finite mesh partition $\mathcal{T}_h$ covering $\overline{\Omega} \subset \mathbb{R}^d$
with closed bounded elements having pairwise disjoint interiors and mesh size
$h = \max_{\kappa \in \mathcal{T}_h} \mathrm{diam}(\kappa)$. -/
structure SimplicialTriangulation (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) where
  /-- Index set of mesh elements $\kappa \in \mathcal{T}_h$. -/
  Elem : Type*
  /-- Finiteness of the element index set. -/
  fintypeElem : Fintype Elem
  /-- Nonemptiness of the triangulation. -/
  nonemptyElem : Nonempty Elem
  /-- Closed mesh cell $\kappa \subset \mathbb{R}^d$ associated with each element. -/
  cell : Elem → Set (EuclideanSpace ℝ (Fin d))
  /-- Closedness of each mesh cell $\kappa \in \mathcal{T}_h$. -/
  isClosed_cell : ∀ κ : Elem, IsClosed (cell κ)
  /-- Exact covering condition $\overline{\Omega} = \bigcup_{\kappa \in \mathcal{T}_h} \kappa$. -/
  cover_eq : (⋃ κ : Elem, cell κ) = closure Ω
  /-- Pairwise disjointness of distinct element interiors. -/
  disjoint_interior : Pairwise fun κ₁ κ₂ ↦ Disjoint (interior (cell κ₁)) (interior (cell κ₂))
  /-- Boundedness of each mesh cell so `Metric.diam (cell κ)` is finite. -/
  isBounded_cell : ∀ κ : Elem, Bornology.IsBounded (cell κ)

attribute [local instance] SimplicialTriangulation.fintypeElem SimplicialTriangulation.nonemptyElem

/-- Global element mesh size $h := \max_{\kappa \in \mathcal{T}_h} \mathrm{diam}(\kappa)$
of a finite simplicial triangulation. -/
noncomputable def SimplicialTriangulation.meshSize {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (Th : SimplicialTriangulation d Ω) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun κ ↦ Metric.diam (Th.cell κ)

/-- Definitional unfolding of `SimplicialTriangulation.meshSize`. -/
lemma SimplicialTriangulation.meshSize_def {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (Th : SimplicialTriangulation d Ω) :
    Th.meshSize =
      Finset.univ.sup' Finset.univ_nonempty fun κ ↦ Metric.diam (Th.cell κ) := by rfl

/-- Nonnegativity of `SimplicialTriangulation.meshSize`. -/
theorem SimplicialTriangulation.meshSize_nonneg {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (Th : SimplicialTriangulation d Ω) :
    0 ≤ Th.meshSize := by
  obtain ⟨κ₀⟩ := Th.nonemptyElem
  exact le_trans Metric.diam_nonneg (Finset.le_sup' (fun κ ↦ Metric.diam (Th.cell κ))
    (Finset.mem_univ κ₀))

/-- Every cell diameter is bounded above by `Th.meshSize`. -/
theorem SimplicialTriangulation.diam_cell_le_meshSize {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (Th : SimplicialTriangulation d Ω) (κ : Th.Elem) :
    Metric.diam (Th.cell κ) ≤ Th.meshSize :=
  Finset.le_sup' (fun e ↦ Metric.diam (Th.cell e)) (Finset.mem_univ κ)

example :
    Nonempty (SimplicialTriangulation.{0} 2 (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
  ⟨{ Elem := Unit
     fintypeElem := inferInstance
     nonemptyElem := ⟨()⟩
     cell := fun _ ↦ closure (Metric.ball 0 1)
     isClosed_cell := fun _ ↦ isClosed_closure
     cover_eq := Set.iUnion_const _
     disjoint_interior := fun _ _ h ↦ absurd rfl h
     isBounded_cell := fun _ ↦ Metric.isBounded_ball.closure }⟩

/-- Semi-discrete Galerkin variational system on a conforming finite-dimensional subspace
$V_h \subseteq H^1_0(\Omega)$ at time $t \in (0, T]$: for every test function $v_h \in V_h$, all
volume and boundary integrands are integrable and both the semi-discrete Richards residual and the
semi-discrete ADE residual vanish. -/
def semiDiscreteGalerkinSystem {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ μΓ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω Γ : Set (EuclideanSpace ℝ (Fin d)))
    (Vh : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ))
    (φh : EuclideanSpace ℝ (Fin d) → ℝ)
    (Kh : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (zIdx : Fin d)
    (dShdt ψh qw dθhchdt θh : EuclideanSpace ℝ (Fin d) → ℝ)
    (Dh : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (qh : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ch qc : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ vh ∈ Vh,
    IntegrableOn (fun x ↦ φh x * dShdt x * vh x) Ω μ ∧
      IntegrableOn (fun x ↦ ∑ i : Fin d,
        (Kh x (ψh x) * (spatialGrad ψh x i + (EuclideanSpace.single zIdx 1) i)) *
          spatialGrad vh x i) Ω μ ∧
      IntegrableOn (fun x ↦ qw x * vh x) Γ μΓ ∧
      IntegrableOn (fun x ↦ dθhchdt x * vh x) Ω μ ∧
      IntegrableOn (fun x ↦ ∑ i : Fin d,
        (θh x * matMulVecEuclidean (Dh x) (spatialGrad ch x) i - ch x * qh x i) *
          spatialGrad vh x i) Ω μ ∧
      IntegrableOn (fun x ↦ qc x * vh x) Γ μΓ ∧
      weakRichardsForm μ μΓ Ω Γ φh Kh zIdx dShdt ψh qw vh = 0 ∧
        weakADEForm μ μΓ Ω Γ dθhchdt θh Dh qh ch qc vh = 0

/-- Definitional unfolding of `semiDiscreteGalerkinSystem`. -/
lemma semiDiscreteGalerkinSystem_def {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ μΓ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω Γ : Set (EuclideanSpace ℝ (Fin d)))
    (Vh : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ))
    (φh : EuclideanSpace ℝ (Fin d) → ℝ)
    (Kh : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (zIdx : Fin d)
    (dShdt ψh qw dθhchdt θh : EuclideanSpace ℝ (Fin d) → ℝ)
    (Dh : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (qh : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ch qc : EuclideanSpace ℝ (Fin d) → ℝ) :
    semiDiscreteGalerkinSystem μ μΓ Ω Γ Vh φh Kh zIdx dShdt ψh qw dθhchdt θh Dh qh ch qc =
      (∀ vh ∈ Vh,
        IntegrableOn (fun x ↦ φh x * dShdt x * vh x) Ω μ ∧
          IntegrableOn (fun x ↦ ∑ i : Fin d,
            (Kh x (ψh x) * (spatialGrad ψh x i + (EuclideanSpace.single zIdx 1) i)) *
              spatialGrad vh x i) Ω μ ∧
          IntegrableOn (fun x ↦ qw x * vh x) Γ μΓ ∧
          IntegrableOn (fun x ↦ dθhchdt x * vh x) Ω μ ∧
          IntegrableOn (fun x ↦ ∑ i : Fin d,
            (θh x * matMulVecEuclidean (Dh x) (spatialGrad ch x) i - ch x * qh x i) *
              spatialGrad vh x i) Ω μ ∧
          IntegrableOn (fun x ↦ qc x * vh x) Γ μΓ ∧
          weakRichardsForm μ μΓ Ω Γ φh Kh zIdx dShdt ψh qw vh = 0 ∧
            weakADEForm μ μΓ Ω Γ dθhchdt θh Dh qh ch qc vh = 0) := by rfl

end WeakFormulations

end Papers.arxiv_2404_03603
