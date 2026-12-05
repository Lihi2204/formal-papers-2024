module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Covington, Nan Chen, Stephen
   Wiggins, Evelyn Lunasin, "Probabilistic Eddy Identification with Uncertainty Quantification",
   arXiv:2405.12342, https://arxiv.org/abs/2405.12342. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Real
public import Papers.arxiv_2405_12342.OkuboWeiss
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Discrete-Element Sea Ice Floe Mechanics and Two-Layer Quasi-Geostrophic Ocean Dynamics

This module formalizes the discrete element method (DEM) sea ice floe mechanics and the two-layer
quasi-geostrophic (QG) ocean model on `EuclideanSpace ℝ (Fin 2)` inside `Papers.arxiv_2405_12342`,
building directly on `TauCeti.PDE.scalarCurl2D`, `TauCeti.PDE.perpGrad2D`,
`TauCeti.PDE.pointwiseDiv`, and `InnerProductSpace.laplacian`:

1. **Arbitrary-shape DEM sea ice floe mechanics**: `floeArea`, `floePolarMoment`, `floeMass`,
   `floeInertia`, surface mass and polar-inertia integral identities, quadratic ocean drag, full
   and simplified floe ODEs, arbitrary-shape uniform-drag reduction, Galilean boost invariance, and
   quiescent dissipation.
2. **Stream-function QG velocity (`TauCeti.PDE.perpGrad2D`), streamlines, incompressibility,
   vorticity, and Okubo–Weiss**: `scalarPartialX`, `scalarPartialY`, streamline conservation,
   solenoidal incompressibility, vorticity–Laplacian identity, and the Hessian representation of
   `okuboWeiss`.
3. **Planar Poisson-bracket Jacobian**: `planarJacobian`, skew-symmetry, advection
   representation, and collinear functional vanishing.
4. **Two-layer QG potential vorticities, mode decomposition, parameters, and periodic wave
   witness**: `qgLayer1PV`, `qgLayer2PV`, barotropic and baroclinic mode identities, mean PV
   gradients with Table 1 consistency, `ekmanDecayRate`, `IsDoublyPeriodic`,
   `IsClassicalTwoLayerQG`, and the smooth doubly periodic cellular barotropic wave witness
   `qgCellularWave`.

## Main declarations

* `Papers.arxiv_2405_12342.floeArea`, `Papers.arxiv_2405_12342.floePolarMoment`,
  `Papers.arxiv_2405_12342.floeMass`, `Papers.arxiv_2405_12342.floeInertia`,
  `Papers.arxiv_2405_12342.setIntegral_density_eq_floeMass`,
  `Papers.arxiv_2405_12342.setIntegral_polarDensity_eq_floeInertia`
* `Papers.arxiv_2405_12342.oceanQuadDragForce`, `Papers.arxiv_2405_12342.oceanQuadDragTorque`,
  `Papers.arxiv_2405_12342.SolvesFloeDynamicsAt`,
  `Papers.arxiv_2405_12342.SolvesSimplifiedFloeDynamicsAt`,
  `Papers.arxiv_2405_12342.solvesFloeDynamicsAt_iff_simplified_of_uniform`,
  `Papers.arxiv_2405_12342.solvesSimplifiedFloeDynamicsAt_galilean`,
  `Papers.arxiv_2405_12342.hasDerivAt_kineticEnergy_of_quiescent`,
  `Papers.arxiv_2405_12342.hasDerivAt_rotationalEnergy_of_quiescent`
* `Papers.arxiv_2405_12342.scalarPartialX`, `Papers.arxiv_2405_12342.scalarPartialY`,
  `Papers.arxiv_2405_12342.contDiff_perpGrad2D`,
  `Papers.arxiv_2405_12342.hasDerivAt_streamFunction_along_perpGrad2D`,
  `Papers.arxiv_2405_12342.pointwiseDiv_perpGrad2D_eq_zero`,
  `Papers.arxiv_2405_12342.isClassicalDivergenceFreeOn_perpGrad2D`,
  `Papers.arxiv_2405_12342.scalarCurl2D_perpGrad2D_eq_laplacian`,
  `Papers.arxiv_2405_12342.okuboWeiss_perpGrad2D_eq`
* `Papers.arxiv_2405_12342.planarJacobian`, `Papers.arxiv_2405_12342.planarJacobian_skew`,
  `Papers.arxiv_2405_12342.planarJacobian_eq_fderiv_perpGrad2D`,
  `Papers.arxiv_2405_12342.planarJacobian_const_mul_self`
* `Papers.arxiv_2405_12342.qgLayer1PV`, `Papers.arxiv_2405_12342.qgLayer2PV`,
  `Papers.arxiv_2405_12342.qgBarotropicPV_eq_laplacian`,
  `Papers.arxiv_2405_12342.qgBaroclinicPV_eq_laplacian_sub`,
  `Papers.arxiv_2405_12342.qgMeanPVGrad1`, `Papers.arxiv_2405_12342.qgMeanPVGrad2`,
  `Papers.arxiv_2405_12342.qgMeanPVGrad_barotropic_eq_zero`,
  `Papers.arxiv_2405_12342.table1_qgMeanPVGrad_approx`,
  `Papers.arxiv_2405_12342.ekmanDecayRate`, `Papers.arxiv_2405_12342.IsDoublyPeriodic`,
  `Papers.arxiv_2405_12342.IsClassicalTwoLayerQG`, `Papers.arxiv_2405_12342.qgCellularWave`,
  `Papers.arxiv_2405_12342.isClassicalTwoLayerQG_qgCellularWave`,
  `Papers.arxiv_2405_12342.okuboWeiss_perpGrad2D_qgCellularWave_core_and_saddle`

## Source correspondence

* Source file: `draft_PhysicaD.tex` (`arXiv:2405.12342`).
* Section 4.1 (, line 236): `oceanQuadDragForce_galilean`,
  `scalarCurl2D_galilean`, `oceanQuadDragTorque_galilean`,
  `solvesSimplifiedFloeDynamicsAt_galilean`.
* Appendix A (, `\eqref{eqn:floe}`, lines 376–410): `floeArea`,
  `floePolarMoment`, `floeMass`, `floeInertia`, `setIntegral_density_eq_floeMass`,
  `setIntegral_polarDensity_eq_floeInertia`, `oceanQuadDragForce`, `oceanQuadDragTorque`,
  `SolvesFloeDynamicsAt`.
* Appendix B (, `\eqref{eqn:vel}`, , lines 411–470):
  `scalarPartialX`, `scalarPartialY`, `TauCeti.PDE.perpGrad2D`,
  `hasDerivAt_streamFunction_along_perpGrad2D`, `pointwiseDiv_perpGrad2D_eq_zero`,
  `isClassicalDivergenceFreeOn_perpGrad2D`, `scalarCurl2D_perpGrad2D_eq_laplacian`,
  `okuboWeiss_perpGrad2D_eq`, `planarJacobian`, `qgLayer1PV`, `qgLayer2PV`,
  `qgBarotropicPV_eq_laplacian`, `qgBaroclinicPV_eq_laplacian_sub`, `qgMeanPVGrad1`,
  `qgMeanPVGrad2`, `table1_qgMeanPVGrad_approx`, `ekmanDecayRate`, `IsDoublyPeriodic`,
  `IsClassicalTwoLayerQG` (plus non-vacuity cellular wave witness `qgCellularWave`,
  `isClassicalTwoLayerQG_qgCellularWave`, `okuboWeiss_perpGrad2D_qgCellularWave_core_and_saddle`).
* Appendix D (, `\eqref{eqn:floe_simplified}`, lines 539–549):
  `SolvesSimplifiedFloeDynamicsAt`, `solvesFloeDynamicsAt_iff_simplified_of_uniform`,
  `hasDerivAt_kineticEnergy_of_quiescent`, `hasDerivAt_rotationalEnergy_of_quiescent`.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2405_12342

open Filter InnerProductSpace Laplacian MeasureTheory Set Topology
open scoped ContDiff ENNReal RealInnerProductSpace Topology

/-! ### 1. Arbitrary-Shape DEM Sea Ice Floe Mechanics -/

/-- Planar Lebesgue area $A = \int_A d\mathbf{x}$ of a floe footprint $A \subseteq \mathbb{R}^2$. -/
def floeArea (A : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  MeasureTheory.Measure.real MeasureTheory.volume A
theorem floeArea_def (A : Set (EuclideanSpace ℝ (Fin 2))) :
    floeArea A = MeasureTheory.Measure.real MeasureTheory.volume A := by rfl
@[simp] theorem floeArea_nonneg (A : Set (EuclideanSpace ℝ (Fin 2))) : 0 ≤ floeArea A := by
  rw [floeArea_def]; exact measureReal_nonneg
@[simp, grind =] theorem floeArea_empty : floeArea ∅ = 0 := by simp [floeArea_def]

/-- Positive `floeArea` implies finite two-dimensional Lebesgue measure. -/
theorem measure_lt_top_of_floeArea_pos {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : 0 < floeArea A) : volume A < ⊤ := by
  rw [floeArea_def, Measure.real] at hA
  exact lt_top_iff_ne_top.mpr (ENNReal.toReal_pos_iff.mp hA).2.ne
/-- Second polar moment of area $J = \int_A \|\mathbf{x} - \mathbf{c}\|^2 \, d\mathbf{x}$ of a floe
footprint $A \subseteq \mathbb{R}^2$ about reference point $\mathbf{c} \in \mathbb{R}^2$. -/
def floePolarMoment (A : Set (EuclideanSpace ℝ (Fin 2))) (c : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ x in A, ‖x - c‖ ^ 2 ∂MeasureTheory.volume
theorem floePolarMoment_def (A : Set (EuclideanSpace ℝ (Fin 2))) (c : EuclideanSpace ℝ (Fin 2)) :
    floePolarMoment A c = ∫ x in A, ‖x - c‖ ^ 2 ∂MeasureTheory.volume := by rfl
@[simp] theorem floePolarMoment_nonneg (A : Set (EuclideanSpace ℝ (Fin 2)))
    (c : EuclideanSpace ℝ (Fin 2)) : 0 ≤ floePolarMoment A c := by
  rw [floePolarMoment_def]; exact integral_nonneg fun _ ↦ sq_nonneg _
@[simp, grind =] theorem floePolarMoment_empty (c : EuclideanSpace ℝ (Fin 2)) :
    floePolarMoment ∅ c = 0 := by simp [floePolarMoment_def]
/-- Positive `floePolarMoment` implies Lebesgue integrability of $x \mapsto \|x - c\|^2$ on $A$. -/
theorem integrableOn_norm_sub_sq_of_floePolarMoment_pos
    {A : Set (EuclideanSpace ℝ (Fin 2))} {c : EuclideanSpace ℝ (Fin 2)}
    (hJ : 0 < floePolarMoment A c) :
    IntegrableOn (fun x ↦ ‖x - c‖ ^ 2) A MeasureTheory.volume := by
  rw [floePolarMoment_def] at hJ; by_contra hnot; exact hJ.ne' (integral_undef hnot)
section FloeInertia
variable (ρIce h : ℝ) (A : Set (EuclideanSpace ℝ (Fin 2))) (c : EuclideanSpace ℝ (Fin 2))
/-- Mass $m_\ell = \rho_{\mathrm{ice}} A h_\ell$ of a sea ice floe of uniform density
$\rho_{\mathrm{ice}}$, thickness $h$, and footprint $A$. -/
def floeMass : ℝ := ρIce * floeArea A * h
theorem floeMass_def : floeMass ρIce h A = ρIce * floeArea A * h := by rfl
/-- Polar moment of inertia $I_\ell = \rho_{\mathrm{ice}} J h_\ell$ of a sea ice floe of uniform
density $\rho_{\mathrm{ice}}$ and thickness $h$ about $\mathbf{c}$. -/
def floeInertia : ℝ := ρIce * floePolarMoment A c * h
theorem floeInertia_def : floeInertia ρIce h A c = ρIce * floePolarMoment A c * h := by rfl
/-- **Surface-density integral identity for floe mass**:
$\int_A \rho_{\mathrm{ice}} h \, d\mathbf{x} = \rho_{\mathrm{ice}} A h$. -/
theorem setIntegral_density_eq_floeMass :
    (∫ _ in A, ρIce * h ∂MeasureTheory.volume) = floeMass ρIce h A := by
  rw [setIntegral_const, smul_eq_mul, floeMass_def, floeArea_def]; ring
/-- **Polar-density integral identity for floe moment of inertia**:
$\int_A h \rho_{\mathrm{ice}} \|\mathbf{x} - \mathbf{c}\|^2 \, d\mathbf{x} =
\rho_{\mathrm{ice}} J h$. -/
theorem setIntegral_polarDensity_eq_floeInertia :
    (∫ x in A, h * ρIce * ‖x - c‖ ^ 2 ∂MeasureTheory.volume) = floeInertia ρIce h A c := by
  rw [integral_const_mul, floeInertia_def, floePolarMoment_def]; ring
end FloeInertia

/-- Floe mass is strictly positive when $\rho_{\mathrm{ice}} > 0$, $h > 0$, and `floeArea A > 0`. -/
theorem floeMass_pos {ρIce h : ℝ} {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hρ : 0 < ρIce) (hh : 0 < h) (hA : 0 < floeArea A) : 0 < floeMass ρIce h A := by
  rw [floeMass_def]; positivity
/-- Polar moment of inertia is strictly positive when $\rho_{\mathrm{ice}} > 0$, $h > 0$, and
`floePolarMoment A c > 0`. -/
theorem floeInertia_pos {ρIce h : ℝ} {A : Set (EuclideanSpace ℝ (Fin 2))}
    {c : EuclideanSpace ℝ (Fin 2)} (hρ : 0 < ρIce) (hh : 0 < h) (hJ : 0 < floePolarMoment A c) :
    0 < floeInertia ρIce h A c := by
  rw [floeInertia_def]; positivity
section OceanDrag
variable (dO ρO : ℝ) (uO : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
/-- Quadratic ocean drag force per unit area
$\mathbf{F}_{\mathrm{o}}(\mathbf{x}) = d_{\mathrm{o}} \rho_{\mathrm{o}}
\|\mathbf{u}_{\mathrm{o}}(\mathbf{x}) - \mathbf{u}^\ell\|
(\mathbf{u}_{\mathrm{o}}(\mathbf{x}) - \mathbf{u}^\ell)$. -/
def oceanQuadDragForce (uFloe x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (dO * ρO * ‖uO x - uFloe‖) • (uO x - uFloe)
theorem oceanQuadDragForce_def (uFloe x : EuclideanSpace ℝ (Fin 2)) :
    oceanQuadDragForce dO ρO uO uFloe x = (dO * ρO * ‖uO x - uFloe‖) • (uO x - uFloe) := by rfl
@[simp, grind =] theorem oceanQuadDragForce_self (x : EuclideanSpace ℝ (Fin 2)) :
    oceanQuadDragForce dO ρO uO (uO x) x = 0 := by simp [oceanQuadDragForce_def]
/-- Galilean invariance of the quadratic ocean drag force under uniform velocity shift $v_0$ and
spatial translation $x_0$. -/
theorem oceanQuadDragForce_galilean (uFloe x x₀ v₀ : EuclideanSpace ℝ (Fin 2)) :
    oceanQuadDragForce dO ρO (fun y ↦ uO (y + x₀) - v₀) (uFloe - v₀) x =
      oceanQuadDragForce dO ρO uO uFloe (x + x₀) := by
  simp [oceanQuadDragForce_def, sub_sub_sub_cancel_right]
/-- Quadratic rotational ocean drag torque coefficient
$\tau_{\mathrm{o}}(\mathbf{x}) = d_{\mathrm{o}} \rho_{\mathrm{o}}
(\frac{1}{2} \nabla \times \mathbf{u}_{\mathrm{o}}(\mathbf{x}) - \omega^\ell)
\lvert \frac{1}{2} \nabla \times \mathbf{u}_{\mathrm{o}}(\mathbf{x}) - \omega^\ell \rvert$. -/
def oceanQuadDragTorque (ωFloe : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  dO * ρO * (TauCeti.PDE.scalarCurl2D uO x / 2 - ωFloe) *
    |TauCeti.PDE.scalarCurl2D uO x / 2 - ωFloe|
theorem oceanQuadDragTorque_def (ωFloe : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    oceanQuadDragTorque dO ρO uO ωFloe x =
      dO * ρO * (TauCeti.PDE.scalarCurl2D uO x / 2 - ωFloe) *
        |TauCeti.PDE.scalarCurl2D uO x / 2 - ωFloe| := by rfl
end OceanDrag
@[simp, grind =] theorem oceanQuadDragForce_zero_ocean (dO ρO : ℝ)
    (uFloe x : EuclideanSpace ℝ (Fin 2)) :
    oceanQuadDragForce dO ρO 0 uFloe x = -(dO * ρO * ‖uFloe‖) • uFloe := by
  simp [oceanQuadDragForce_def, smul_neg]
@[simp, grind =] theorem oceanQuadDragTorque_zero_ocean (dO ρO ωFloe : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    oceanQuadDragTorque dO ρO 0 ωFloe x = -dO * ρO * ωFloe * |ωFloe| := by
  rw [oceanQuadDragTorque_def, TauCeti.PDE.scalarCurl2D_zero]
  simp only [zero_div, zero_sub, abs_neg]; ring
private lemma fderiv_shift_sub_const (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x₀ v₀ x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y ↦ u (y + x₀) - v₀) x = fderiv ℝ u (x + x₀) := by
  let shiftSub : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦ z - x₀
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦ u (y + x₀) - v₀
  change fderiv ℝ g x = fderiv ℝ u (x + x₀)
  by_cases hu : DifferentiableAt ℝ u (x + x₀)
  · have hg : HasFDerivAt g ((fderiv ℝ u (x + x₀)).comp (ContinuousLinearMap.id ℝ _)) x :=
      (hu.hasFDerivAt.comp x ((hasFDerivAt_id x).add_const x₀)).sub_const v₀
    rw [hg.fderiv, ContinuousLinearMap.comp_id]
  · have hnot : ¬ DifferentiableAt ℝ g x := fun hg ↦ by
      have hx : shiftSub (x + x₀) = x := add_sub_cancel_right x x₀
      have hga : DifferentiableAt ℝ g (shiftSub (x + x₀)) := hx.symm ▸ hg
      have h1 : DifferentiableAt ℝ (fun z ↦ g (shiftSub z) + v₀) (x + x₀) :=
        (hga.comp (x + x₀) (differentiableAt_id.sub_const x₀)).add_const v₀
      have heq : (fun z ↦ g (shiftSub z) + v₀) = u := by ext z; simp [g, shiftSub]
      exact hu (heq ▸ h1)
    rw [fderiv_zero_of_not_differentiableAt hnot, fderiv_zero_of_not_differentiableAt hu]
/-- Galilean invariance of scalar relative vorticity under spatial translation $x_0$ and uniform
velocity shift $-v_0$. -/
theorem scalarCurl2D_galilean (uO : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x₀ v₀ x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.PDE.scalarCurl2D (fun y ↦ uO (y + x₀) - v₀) x =
      TauCeti.PDE.scalarCurl2D uO (x + x₀) := by
  simp only [TauCeti.PDE.scalarCurl2D_def, fderiv_shift_sub_const uO x₀ v₀ x]
/-- Galilean invariance of `oceanQuadDragTorque` under spatial translation $x_0$ and uniform
velocity shift $-v_0$. -/
theorem oceanQuadDragTorque_galilean (dO ρO : ℝ)
    (uO : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (ωFloe : ℝ)
    (x₀ v₀ x : EuclideanSpace ℝ (Fin 2)) :
    oceanQuadDragTorque dO ρO (fun y ↦ uO (y + x₀) - v₀) ωFloe x =
      oceanQuadDragTorque dO ρO uO ωFloe (x + x₀) := by
  rw [oceanQuadDragTorque_def, oceanQuadDragTorque_def, scalarCurl2D_galilean]
section FloeODE
variable (dO ρO ρIce h : ℝ) (A : ℝ → Set (EuclideanSpace ℝ (Fin 2)))
  (uO : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
  (xFloe uFloe : ℝ → EuclideanSpace ℝ (Fin 2)) (ΩFloe ωFloe : ℝ → ℝ) (t : ℝ)
/-- Pointwise-in-time solution predicate for the arbitrary-shape DEM sea ice floe governing ODE
system with surface integrals over the time-indexed floe footprint $A(t) \subseteq \mathbb{R}^2$:
$\dot{\mathbf{x}}^\ell = \mathbf{u}^\ell$, $m_\ell \dot{\mathbf{u}}^\ell =
\int_{A(t)} \mathbf{F}_{\mathrm{o}}^\ell(\mathbf{x}, t)\,d\mathbf{x}$,
$\dot{\Omega}^\ell = \omega^\ell$, and $I_\ell \dot{\omega}^\ell =
\int_{A(t)} \tau_{\mathrm{o}}^\ell(\mathbf{x}, t)\|\mathbf{x} - \mathbf{x}^\ell\|^2\,d\mathbf{x}$.
-/
def SolvesFloeDynamicsAt : Prop :=
  HasDerivAt xFloe (uFloe t) t ∧
  (∃ du : EuclideanSpace ℝ (Fin 2), HasDerivAt uFloe du t ∧ floeMass ρIce h (A t) • du =
    ∫ x in A t, oceanQuadDragForce dO ρO (uO t) (uFloe t) x ∂MeasureTheory.volume) ∧
  HasDerivAt ΩFloe (ωFloe t) t ∧
  (∃ dω : ℝ, HasDerivAt ωFloe dω t ∧ floeInertia ρIce h (A t) (xFloe t) * dω =
    ∫ x in A t,
      oceanQuadDragTorque dO ρO (uO t) (ωFloe t) x * ‖x - xFloe t‖ ^ 2 ∂MeasureTheory.volume)
theorem solvesFloeDynamicsAt_def :
    SolvesFloeDynamicsAt dO ρO ρIce h A uO xFloe uFloe ΩFloe ωFloe t =
      (HasDerivAt xFloe (uFloe t) t ∧
      (∃ du : EuclideanSpace ℝ (Fin 2), HasDerivAt uFloe du t ∧ floeMass ρIce h (A t) • du =
        ∫ x in A t, oceanQuadDragForce dO ρO (uO t) (uFloe t) x ∂MeasureTheory.volume) ∧
      HasDerivAt ΩFloe (ωFloe t) t ∧
      (∃ dω : ℝ, HasDerivAt ωFloe dω t ∧ floeInertia ρIce h (A t) (xFloe t) * dω =
        ∫ x in A t, oceanQuadDragTorque dO ρO (uO t) (ωFloe t) x *
          ‖x - xFloe t‖ ^ 2 ∂MeasureTheory.volume)) := by rfl
/-- Pointwise-in-time solution predicate for the simplified center-of-mass DEM sea ice floe ODE
system: $\dot{\mathbf{x}}^\ell = \mathbf{u}^\ell$,
$\dot{\mathbf{u}}^\ell = (h_\ell \rho_{\mathrm{ice}})^{-1}
\mathbf{F}_{\mathrm{o}}^\ell(\mathbf{x}^\ell, t)$, $\dot{\Omega}^\ell = \omega^\ell$, and
$\dot{\omega}^\ell = (h_\ell \rho_{\mathrm{ice}})^{-1}
\tau_{\mathrm{o}}^\ell(\mathbf{x}^\ell, t)$. -/
def SolvesSimplifiedFloeDynamicsAt : Prop :=
  HasDerivAt xFloe (uFloe t) t ∧
  HasDerivAt uFloe ((h * ρIce)⁻¹ • oceanQuadDragForce dO ρO (uO t) (uFloe t) (xFloe t)) t ∧
  HasDerivAt ΩFloe (ωFloe t) t ∧
  HasDerivAt ωFloe (oceanQuadDragTorque dO ρO (uO t) (ωFloe t) (xFloe t) / (h * ρIce)) t
theorem solvesSimplifiedFloeDynamicsAt_def :
    SolvesSimplifiedFloeDynamicsAt dO ρO ρIce h uO xFloe uFloe ΩFloe ωFloe t =
      (HasDerivAt xFloe (uFloe t) t ∧
      HasDerivAt uFloe ((h * ρIce)⁻¹ • oceanQuadDragForce dO ρO (uO t) (uFloe t) (xFloe t)) t ∧
      HasDerivAt ΩFloe (ωFloe t) t ∧
      HasDerivAt ωFloe (oceanQuadDragTorque dO ρO (uO t) (ωFloe t) (xFloe t) / (h * ρIce)) t) := by
  rfl
end FloeODE
@[simp, grind =] theorem solvesFloeDynamicsAt_iff {dO ρO ρIce h : ℝ}
    {A : ℝ → Set (EuclideanSpace ℝ (Fin 2))}
    {uO : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {xFloe uFloe : ℝ → EuclideanSpace ℝ (Fin 2)} {ΩFloe ωFloe : ℝ → ℝ} {t : ℝ} :
    SolvesFloeDynamicsAt dO ρO ρIce h A uO xFloe uFloe ΩFloe ωFloe t ↔
      HasDerivAt xFloe (uFloe t) t ∧
      (∃ du : EuclideanSpace ℝ (Fin 2), HasDerivAt uFloe du t ∧ floeMass ρIce h (A t) • du =
        ∫ x in A t, oceanQuadDragForce dO ρO (uO t) (uFloe t) x ∂MeasureTheory.volume) ∧
      HasDerivAt ΩFloe (ωFloe t) t ∧
      (∃ dω : ℝ, HasDerivAt ωFloe dω t ∧ floeInertia ρIce h (A t) (xFloe t) * dω =
        ∫ x in A t, oceanQuadDragTorque dO ρO (uO t) (ωFloe t) x *
          ‖x - xFloe t‖ ^ 2 ∂MeasureTheory.volume) := by rfl
@[simp, grind =] theorem solvesSimplifiedFloeDynamicsAt_iff {dO ρO ρIce h : ℝ}
    {uO : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {xFloe uFloe : ℝ → EuclideanSpace ℝ (Fin 2)} {ΩFloe ωFloe : ℝ → ℝ} {t : ℝ} :
    SolvesSimplifiedFloeDynamicsAt dO ρO ρIce h uO xFloe uFloe ΩFloe ωFloe t ↔
      HasDerivAt xFloe (uFloe t) t ∧
      HasDerivAt uFloe ((h * ρIce)⁻¹ • oceanQuadDragForce dO ρO (uO t) (uFloe t) (xFloe t)) t ∧
      HasDerivAt ΩFloe (ωFloe t) t ∧
      HasDerivAt ωFloe (oceanQuadDragTorque dO ρO (uO t) (ωFloe t) (xFloe t) / (h * ρIce)) t := by
  rfl
/-- **Arbitrary-shape uniform-drag reduction theorem.** For any measurable floe footprint $A(t)$
with positive density $\rho_{\mathrm{ice}} > 0$, thickness $h > 0$, area `floeArea (A t) > 0`, and
polar moment `floePolarMoment (A t) (xFloe t) > 0`, if the quadratic ocean drag force and torque
density are spatially constant over $A(t)$ and equal to their values at `xFloe t`, then the surface
integral floe dynamics holds iff the shape-independent simplified floe dynamics holds. -/
theorem solvesFloeDynamicsAt_iff_simplified_of_uniform
    {dO ρO ρIce h : ℝ} {A : ℝ → Set (EuclideanSpace ℝ (Fin 2))}
    {uO : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {xFloe uFloe : ℝ → EuclideanSpace ℝ (Fin 2)} {ΩFloe ωFloe : ℝ → ℝ} {t : ℝ}
    (hA : MeasurableSet (A t)) (hρIce : 0 < ρIce) (hh : 0 < h)
    (hArea : 0 < floeArea (A t)) (hPolar : 0 < floePolarMoment (A t) (xFloe t))
    (hF : ∀ x ∈ A t, oceanQuadDragForce dO ρO (uO t) (uFloe t) x =
      oceanQuadDragForce dO ρO (uO t) (uFloe t) (xFloe t))
    (hτ : ∀ x ∈ A t, oceanQuadDragTorque dO ρO (uO t) (ωFloe t) x =
      oceanQuadDragTorque dO ρO (uO t) (ωFloe t) (xFloe t)) :
    SolvesFloeDynamicsAt dO ρO ρIce h A uO xFloe uFloe ΩFloe ωFloe t ↔
      SolvesSimplifiedFloeDynamicsAt dO ρO ρIce h uO xFloe uFloe ΩFloe ωFloe t := by
  have hF_int : (∫ x in A t, oceanQuadDragForce dO ρO (uO t) (uFloe t) x ∂volume) =
      floeArea (A t) • oceanQuadDragForce dO ρO (uO t) (uFloe t) (xFloe t) := by
    rw [setIntegral_congr_fun hA hF, setIntegral_const, floeArea_def]
  have hτ_int : (∫ x in A t,
      oceanQuadDragTorque dO ρO (uO t) (ωFloe t) x * ‖x - xFloe t‖ ^ 2 ∂volume) =
      oceanQuadDragTorque dO ρO (uO t) (ωFloe t) (xFloe t) * floePolarMoment (A t) (xFloe t) := by
    rw [setIntegral_congr_fun hA (fun x hx ↦ by rw [hτ x hx]), integral_const_mul,
      floePolarMoment_def]
  have hm_ne : floeMass ρIce h (A t) ≠ 0 := (floeMass_pos hρIce hh hArea).ne'
  have hI_ne : floeInertia ρIce h (A t) (xFloe t) ≠ 0 := (floeInertia_pos hρIce hh hPolar).ne'
  have hρh_ne : h * ρIce ≠ 0 := (mul_pos hh hρIce).ne'
  have hArea_ne : floeArea (A t) ≠ 0 := hArea.ne'
  have hPolar_ne : floePolarMoment (A t) (xFloe t) ≠ 0 := hPolar.ne'
  rw [solvesFloeDynamicsAt_iff, solvesSimplifiedFloeDynamicsAt_iff, hF_int, hτ_int]
  constructor
  · rintro ⟨hx, ⟨du, hdu, hm_eq⟩, hΩ, ⟨dω, hdω, hI_eq⟩⟩
    have hdu_eq : du = (h * ρIce)⁻¹ • oceanQuadDragForce dO ρO (uO t) (uFloe t) (xFloe t) := by
      have h1 := congrArg ((floeMass ρIce h (A t))⁻¹ • ·) hm_eq
      simp only [smul_smul, inv_mul_cancel₀ hm_ne, one_smul] at h1
      rw [h1, floeMass_def]; congr 1; field_simp
    have hdω_eq : dω = oceanQuadDragTorque dO ρO (uO t) (ωFloe t) (xFloe t) / (h * ρIce) := by
      apply mul_left_cancel₀ hI_ne; rw [hI_eq, floeInertia_def]; field_simp
    exact ⟨hx, hdu_eq ▸ hdu, hΩ, hdω_eq ▸ hdω⟩
  · rintro ⟨hx, hu, hΩ, hω⟩
    refine ⟨hx, ⟨_, hu, by rw [floeMass_def, smul_smul]; congr 1; field_simp⟩,
      hΩ, ⟨_, hω, by rw [floeInertia_def]; field_simp⟩⟩
/-- **Galilean boost invariance of simplified floe dynamics.** Shifting floe displacement by
$\mathbf{x}'(s) = \mathbf{x}(s) - s \mathbf{v}_0$, floe velocity by
$\mathbf{u}'(s) = \mathbf{u}(s) - \mathbf{v}_0$, and ocean velocity into the boosted frame
$\mathbf{u}_{\mathrm{o}}'(s, \mathbf{y}) = \mathbf{u}_{\mathrm{o}}(s, \mathbf{y} + s \mathbf{v}_0) -
\mathbf{v}_0$ preserves `SolvesSimplifiedFloeDynamicsAt`. -/
theorem solvesSimplifiedFloeDynamicsAt_galilean {dO ρO ρIce h : ℝ}
    {uO : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {xFloe uFloe : ℝ → EuclideanSpace ℝ (Fin 2)} {ΩFloe ωFloe : ℝ → ℝ}
    (v₀ : EuclideanSpace ℝ (Fin 2)) {t : ℝ}
    (hsol : SolvesSimplifiedFloeDynamicsAt dO ρO ρIce h uO xFloe uFloe ΩFloe ωFloe t) :
    SolvesSimplifiedFloeDynamicsAt dO ρO ρIce h (fun s y ↦ uO s (y + s • v₀) - v₀)
      (fun s ↦ xFloe s - s • v₀) (fun s ↦ uFloe s - v₀) ΩFloe ωFloe t := by
  rcases solvesSimplifiedFloeDynamicsAt_iff.mp hsol with ⟨hx, hu, hΩ, hω⟩
  rw [solvesSimplifiedFloeDynamicsAt_iff]
  have hv₀ : HasDerivAt (fun s : ℝ ↦ s • v₀) v₀ t := by
    simpa [one_smul] using (hasDerivAt_id t).smul_const v₀
  have hF_eq : oceanQuadDragForce dO ρO (fun y ↦ uO t (y + t • v₀) - v₀)
      (uFloe t - v₀) (xFloe t - t • v₀) = oceanQuadDragForce dO ρO (uO t) (uFloe t) (xFloe t) := by
    rw [oceanQuadDragForce_galilean, sub_add_cancel]
  have hτ_eq : oceanQuadDragTorque dO ρO (fun y ↦ uO t (y + t • v₀) - v₀)
      (ωFloe t) (xFloe t - t • v₀) = oceanQuadDragTorque dO ρO (uO t) (ωFloe t) (xFloe t) := by
    rw [oceanQuadDragTorque_galilean, sub_add_cancel]
  exact ⟨hx.sub hv₀, hF_eq ▸ hu.sub_const v₀, hΩ, hτ_eq ▸ hω⟩
/-- **Exact translational kinetic-energy dissipation rate in a quiescent ocean**
($\mathbf{u}_{\mathrm{o}} = 0$): $\frac{d}{dt} \bigl(\frac{1}{2} \|\mathbf{u}^\ell(t)\|^2\bigr) =
-\frac{d_{\mathrm{o}} \rho_{\mathrm{o}}}{h \rho_{\mathrm{ice}}} \|\mathbf{u}^\ell(t)\|^3$. -/
theorem hasDerivAt_kineticEnergy_of_quiescent {dO ρO ρIce h : ℝ}
    {xFloe uFloe : ℝ → EuclideanSpace ℝ (Fin 2)} {ΩFloe ωFloe : ℝ → ℝ} {t : ℝ}
    (hsol : SolvesSimplifiedFloeDynamicsAt dO ρO ρIce h 0 xFloe uFloe ΩFloe ωFloe t) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖uFloe s‖ ^ 2)
      (-(dO * ρO / (h * ρIce)) * ‖uFloe t‖ ^ 3) t := by
  have hu := (solvesSimplifiedFloeDynamicsAt_iff.mp hsol).2.1
  have hrew : (fun s ↦ (1 / 2 : ℝ) * ‖uFloe s‖ ^ 2) =
      fun s ↦ (1 / 2 : ℝ) * ⟪uFloe s, uFloe s⟫_ℝ := by ext s; rw [real_inner_self_eq_norm_sq]
  rw [hrew]; convert (hu.inner ℝ hu).const_mul (1 / 2 : ℝ) using 1
  simp only [Pi.zero_apply, oceanQuadDragForce_zero_ocean, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
/-- In a quiescent ocean with positive physical parameters, the translational kinetic-energy time
derivative is nonpositive, and strictly negative whenever $\mathbf{u}^\ell(t) \ne 0$. -/
theorem kineticEnergy_deriv_nonpos_and_neg_of_quiescent
    {dO ρO ρIce h : ℝ} (hdO : 0 < dO) (hρO : 0 < ρO) (hρIce : 0 < ρIce) (hh : 0 < h)
    (u : EuclideanSpace ℝ (Fin 2)) :
    -(dO * ρO / (h * ρIce)) * ‖u‖ ^ 3 ≤ 0 ∧
      (u ≠ 0 → -(dO * ρO / (h * ρIce)) * ‖u‖ ^ 3 < 0) := by
  have hc : 0 < dO * ρO / (h * ρIce) := by positivity
  exact ⟨by linarith [mul_nonneg hc.le (pow_nonneg (norm_nonneg u) 3)],
    fun hu ↦ by linarith [mul_pos hc (pow_pos (norm_pos_iff.mpr hu) 3)]⟩
/-- **Exact rotational energy dissipation rate in a quiescent ocean**
($\mathbf{u}_{\mathrm{o}} = 0$): $\frac{d}{dt} \bigl(\frac{1}{2} \omega^\ell(t)^2\bigr) =
-\frac{d_{\mathrm{o}} \rho_{\mathrm{o}}}{h \rho_{\mathrm{ice}}} |\omega^\ell(t)|^3$. -/
theorem hasDerivAt_rotationalEnergy_of_quiescent {dO ρO ρIce h : ℝ}
    {xFloe uFloe : ℝ → EuclideanSpace ℝ (Fin 2)} {ΩFloe ωFloe : ℝ → ℝ} {t : ℝ}
    (hsol : SolvesSimplifiedFloeDynamicsAt dO ρO ρIce h 0 xFloe uFloe ΩFloe ωFloe t) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ωFloe s ^ 2)
      (-(dO * ρO / (h * ρIce)) * |ωFloe t| ^ 3) t := by
  have hω := (solvesSimplifiedFloeDynamicsAt_iff.mp hsol).2.2.2
  have hsq := hω.mul hω
  simp_rw [sq]; convert hsq.const_mul (1 / 2 : ℝ) using 1
  simp only [Pi.zero_apply, oceanQuadDragTorque_zero_ocean]
  have habs : ωFloe t ^ 2 * |ωFloe t| = |ωFloe t| ^ 3 := by rw [← sq_abs (ωFloe t)]; ring
  rw [← habs]; ring
/-- In a quiescent ocean with positive physical parameters, the rotational energy time derivative
is nonpositive, and strictly negative whenever $\omega_0 \ne 0$. -/
theorem rotationalEnergy_deriv_nonpos_and_neg_of_quiescent
    {dO ρO ρIce h : ℝ} (hdO : 0 < dO) (hρO : 0 < ρO) (hρIce : 0 < ρIce) (hh : 0 < h) (ω₀ : ℝ) :
    -(dO * ρO / (h * ρIce)) * |ω₀| ^ 3 ≤ 0 ∧
      (ω₀ ≠ 0 → -(dO * ρO / (h * ρIce)) * |ω₀| ^ 3 < 0) := by
  have hc : 0 < dO * ρO / (h * ρIce) := by positivity
  exact ⟨by linarith [mul_nonneg hc.le (pow_nonneg (abs_nonneg ω₀) 3)],
    fun hω ↦ by linarith [mul_pos hc (pow_pos (abs_pos.mpr hω) 3)]⟩

/-! ### 2. Stream-Function QG Velocity, Streamlines, Incompressibility, Vorticity, and OW -/

section ScalarPartials
variable (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2))
/-- First spatial partial derivative $\partial \psi / \partial x_0$ of a scalar planar field. -/
def scalarPartialX : ℝ := fderiv ℝ ψ x planarBasisX
/-- Second spatial partial derivative $\partial \psi / \partial x_1$ of a scalar planar field. -/
def scalarPartialY : ℝ := fderiv ℝ ψ x planarBasisY
theorem scalarPartialX_def : scalarPartialX ψ x = fderiv ℝ ψ x planarBasisX := by rfl
theorem scalarPartialY_def : scalarPartialY ψ x = fderiv ℝ ψ x planarBasisY := by rfl
@[simp, grind =] theorem scalarPartialX_zero : scalarPartialX 0 x = 0 := by
  simp [scalarPartialX_def]
@[simp, grind =] theorem scalarPartialY_zero : scalarPartialY 0 x = 0 := by
  simp [scalarPartialY_def]
@[simp, grind =] theorem scalarPartialX_neg : scalarPartialX (-ψ) x = -scalarPartialX ψ x := by
  simp [scalarPartialX_def, fderiv_neg]
@[simp, grind =] theorem scalarPartialY_neg : scalarPartialY (-ψ) x = -scalarPartialY ψ x := by
  simp [scalarPartialY_def, fderiv_neg]
end ScalarPartials
@[simp] theorem scalarPartialX_const (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    scalarPartialX (fun _ ↦ c) x = 0 := by simp [scalarPartialX_def]
@[simp] theorem scalarPartialY_const (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    scalarPartialY (fun _ ↦ c) x = 0 := by simp [scalarPartialY_def]
section ScalarPartialsSmul
variable (c : ℝ) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2))
@[simp, grind =] theorem scalarPartialX_const_smul :
    scalarPartialX (c • ψ) x = c * scalarPartialX ψ x := by
  simp [scalarPartialX_def, fderiv_const_smul_field]
@[simp, grind =] theorem scalarPartialY_const_smul :
    scalarPartialY (c • ψ) x = c * scalarPartialY ψ x := by
  simp [scalarPartialY_def, fderiv_const_smul_field]
@[simp] theorem scalarPartialX_const_mul :
    scalarPartialX (fun y ↦ c * ψ y) x = c * scalarPartialX ψ x := scalarPartialX_const_smul c ψ x
@[simp] theorem scalarPartialY_const_mul :
    scalarPartialY (fun y ↦ c * ψ y) x = c * scalarPartialY ψ x := scalarPartialY_const_smul c ψ x
end ScalarPartialsSmul

section ScalarPartialsAdd
variable {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
@[simp, grind =] theorem scalarPartialX_add
    (h₁ : DifferentiableAt ℝ ψ₁ x) (h₂ : DifferentiableAt ℝ ψ₂ x) :
    scalarPartialX (ψ₁ + ψ₂) x = scalarPartialX ψ₁ x + scalarPartialX ψ₂ x := by
  simp [scalarPartialX_def, fderiv_add h₁ h₂]
@[simp, grind =] theorem scalarPartialY_add
    (h₁ : DifferentiableAt ℝ ψ₁ x) (h₂ : DifferentiableAt ℝ ψ₂ x) :
    scalarPartialY (ψ₁ + ψ₂) x = scalarPartialY ψ₁ x + scalarPartialY ψ₂ x := by
  simp [scalarPartialY_def, fderiv_add h₁ h₂]
@[simp, grind =] theorem scalarPartialX_sub
    (h₁ : DifferentiableAt ℝ ψ₁ x) (h₂ : DifferentiableAt ℝ ψ₂ x) :
    scalarPartialX (ψ₁ - ψ₂) x = scalarPartialX ψ₁ x - scalarPartialX ψ₂ x := by
  simp [scalarPartialX_def, fderiv_sub h₁ h₂]
@[simp, grind =] theorem scalarPartialY_sub
    (h₁ : DifferentiableAt ℝ ψ₁ x) (h₂ : DifferentiableAt ℝ ψ₂ x) :
    scalarPartialY (ψ₁ - ψ₂) x = scalarPartialY ψ₁ x - scalarPartialY ψ₂ x := by
  simp [scalarPartialY_def, fderiv_sub h₁ h₂]
end ScalarPartialsAdd

private lemma gradient_apply_coord (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    gradient ψ x i = fderiv ℝ ψ x (EuclideanSpace.single i 1) := by
  have h : ⟪gradient ψ x, EuclideanSpace.single i 1⟫_ℝ =
      fderiv ℝ ψ x (EuclideanSpace.single i 1) := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  rw [← h, PiLp.inner_apply, Fin.sum_univ_two]
  fin_cases i <;> simp

private lemma perpGrad2D_eq_planarVec (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.PDE.perpGrad2D ψ x = planarVec (-scalarPartialY ψ x) (scalarPartialX ψ x) := by
  ext i; fin_cases i
  · simp [TauCeti.PDE.perpGrad2D_apply_zero, gradient_apply_coord, scalarPartialY_def,
      planarBasisY_def]
  · simp [TauCeti.PDE.perpGrad2D_apply_one, gradient_apply_coord, scalarPartialX_def,
      planarBasisX_def]

/-- A $C^{n+1}$ stream function $\psi$ induces a $C^n$ quasi-geostrophic velocity field
$\nabla^\perp \psi = (-\partial_y \psi, \partial_x \psi)$. -/
theorem contDiff_perpGrad2D {n : WithTop ℕ∞} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : ContDiff ℝ (n + 1) ψ) : ContDiff ℝ n (TauCeti.PDE.perpGrad2D ψ) := by
  have hd : ContDiff ℝ n (fderiv ℝ ψ) := hψ.fderiv_right le_rfl
  have hx := (ContinuousLinearMap.apply ℝ ℝ planarBasisX).contDiff.comp hd
  have hy := (ContinuousLinearMap.apply ℝ ℝ planarBasisY).contDiff.comp hd
  rw [funext (perpGrad2D_eq_planarVec ψ)]; exact contDiff_planarVec hy.neg hx
/-- **Streamline conservation along QG flow.** Any trajectory $\gamma$ tangent to
`TauCeti.PDE.perpGrad2D ψ` at time $t$ conserves the stream function $\psi(\gamma(t))$ to first
order: $\frac{d}{dt}(\psi \circ \gamma)(t) = 0$. -/
theorem hasDerivAt_streamFunction_along_perpGrad2D
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hψ : DifferentiableAt ℝ ψ (γ t)) (hγ : HasDerivAt γ (TauCeti.PDE.perpGrad2D ψ (γ t)) t) :
    HasDerivAt (ψ ∘ γ) 0 t := by
  convert hψ.hasFDerivAt.comp_hasDerivAt t hγ using 1
  rw [perpGrad2D_eq_planarVec, planarVec_eq_smul_add_smul, map_add, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul, ← scalarPartialX_def, ← scalarPartialY_def]; ring
private lemma velPartials_perpGrad2D_of_contDiffAt
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hψ : ContDiffAt ℝ 2 ψ x) :
    velPartialUX (TauCeti.PDE.perpGrad2D ψ) x =
      -fderiv ℝ (fderiv ℝ ψ) x planarBasisX planarBasisY ∧
    velPartialUY (TauCeti.PDE.perpGrad2D ψ) x =
      -fderiv ℝ (fderiv ℝ ψ) x planarBasisY planarBasisY ∧
    velPartialVX (TauCeti.PDE.perpGrad2D ψ) x =
      fderiv ℝ (fderiv ℝ ψ) x planarBasisX planarBasisX ∧
    velPartialVY (TauCeti.PDE.perpGrad2D ψ) x =
      fderiv ℝ (fderiv ℝ ψ) x planarBasisY planarBasisX := by
  have hψ' : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hf : HasFDerivAt (fun y ↦ -scalarPartialY ψ y) _ x :=
    ((ContinuousLinearMap.apply ℝ ℝ planarBasisY).hasFDerivAt.comp x hψ'.hasFDerivAt).neg
  have hg : HasFDerivAt (scalarPartialX ψ) _ x :=
    (ContinuousLinearMap.apply ℝ ℝ planarBasisX).hasFDerivAt.comp x hψ'.hasFDerivAt
  obtain ⟨hux, huy, hvx, hvy⟩ := velPartials_of_hasFDerivAt_planarVec hf hg
  rw [funext (perpGrad2D_eq_planarVec ψ)]
  exact ⟨by simpa using hux, by simpa using huy, by simpa using hvx, by simpa using hvy⟩
/-- **Vanishing pointwise divergence of QG velocity.** For any $C^2$ stream function $\psi$,
$\mathrm{div}(\nabla^\perp \psi)(x) = 0$. -/
theorem pointwiseDiv_perpGrad2D_eq_zero
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : ContDiff ℝ 2 ψ) (x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.PDE.pointwiseDiv (TauCeti.PDE.perpGrad2D ψ) x = 0 := by
  obtain ⟨hux, _, _, hvy⟩ := velPartials_perpGrad2D_of_contDiffAt (hψ.contDiffAt (x := x))
  have hsymm :=
    ((hψ.contDiffAt (x := x)).isSymmSndFDerivAt (n := 2) (by simp)) planarBasisX planarBasisY
  rw [TauCeti.PDE.pointwiseDiv_euclideanFinTwo_eq, ← planarBasisX_def, ← planarBasisY_def,
    ← velPartialUX_def, ← velPartialVY_def, hux, hvy, hsymm]
  ring
/-- **Classical incompressibility of QG velocity.** Every $C^2$ stream function $\psi$ generates a
classically divergence-free velocity field $\nabla^\perp \psi$ on $\mathbb{R}^2$. -/
theorem isClassicalDivergenceFreeOn_perpGrad2D
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : ContDiff ℝ 2 ψ) :
    TauCeti.PDE.IsClassicalDivergenceFreeOn univ (TauCeti.PDE.perpGrad2D ψ) := by
  rw [TauCeti.PDE.isClassicalDivergenceFreeOn_iff]
  have h11 : ((1 : WithTop ℕ∞) + 1) = 2 := by norm_num
  have h1 : ContDiff ℝ 1 (TauCeti.PDE.perpGrad2D ψ) := contDiff_perpGrad2D (h11.symm ▸ hψ)
  exact ⟨(h1.differentiable one_ne_zero).differentiableOn,
    fun x _ ↦ pointwiseDiv_perpGrad2D_eq_zero hψ x⟩
/-- **Vorticity–Laplacian identity for QG flow.** For $\psi$ of class $C^2$ at $x$, the scalar
relative vorticity $\mathrm{curl}_{2\mathrm{D}}(\nabla^\perp \psi)(x)$ equals the Laplacian
$\Delta \psi(x)$. -/
theorem scalarCurl2D_perpGrad2D_eq_laplacian
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hψ : ContDiffAt ℝ 2 ψ x) :
    TauCeti.PDE.scalarCurl2D (TauCeti.PDE.perpGrad2D ψ) x = Δ ψ x := by
  obtain ⟨_, huy, hvx, _⟩ := velPartials_perpGrad2D_of_contDiffAt hψ
  rw [TauCeti.PDE.scalarCurl2D_def, ← planarBasisX_def, ← planarBasisY_def,
    ← velPartialVX_def, ← velPartialUY_def, hvx, huy,
    congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis ψ (EuclideanSpace.basisFun (Fin 2) ℝ)) x]
  simp only [Fin.sum_univ_two, Fin.isValue, EuclideanSpace.basisFun_apply, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, ← planarBasisX_def, ← planarBasisY_def]; ring
/-- **Hessian representation of the Okubo–Weiss parameter of a QG velocity field**:
$\mathrm{OW}(\nabla^\perp \psi)(x) =
4 (D^2\psi(x)(e_0, e_1))^2 - 4 \, D^2\psi(x)(e_0, e_0)\,D^2\psi(x)(e_1, e_1)$. -/
theorem okuboWeiss_perpGrad2D_eq {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    okuboWeiss (TauCeti.PDE.perpGrad2D ψ) x =
      4 * (fderiv ℝ (fderiv ℝ ψ) x planarBasisX planarBasisY) ^ 2 -
        4 * (fderiv ℝ (fderiv ℝ ψ) x planarBasisX planarBasisX) *
          (fderiv ℝ (fderiv ℝ ψ) x planarBasisY planarBasisY) := by
  obtain ⟨hux, huy, hvx, _⟩ := velPartials_perpGrad2D_of_contDiffAt (hψ.contDiffAt (x := x))
  rw [okuboWeiss_of_pointwiseDiv_eq_zero (pointwiseDiv_perpGrad2D_eq_zero hψ x), hux, hvx, huy]
  ring

/-! ### 3. Planar Poisson-Bracket Jacobian -/

section PlanarJacobian
variable (ψ q : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2))
/-- Planar Poisson-bracket Jacobian
$J(\psi, q)(x) = \partial_x \psi(x)\,\partial_y q(x) - \partial_y \psi(x)\,\partial_x q(x)$. -/
def planarJacobian : ℝ :=
  scalarPartialX ψ x * scalarPartialY q x - scalarPartialY ψ x * scalarPartialX q x
theorem planarJacobian_def : planarJacobian ψ q x =
    scalarPartialX ψ x * scalarPartialY q x - scalarPartialY ψ x * scalarPartialX q x := by rfl
@[simp, grind =] theorem planarJacobian_self : planarJacobian ψ ψ x = 0 := by
  rw [planarJacobian_def]; ring
/-- Skew-symmetry $J(\psi, q)(x) = -J(q, \psi)(x)$ of the planar Jacobian. -/
theorem planarJacobian_skew : planarJacobian ψ q x = -planarJacobian q ψ x := by
  rw [planarJacobian_def, planarJacobian_def]; ring
/-- Advection representation $J(\psi, q)(x) = D q(x)(\nabla^\perp \psi(x))$ of the planar
Jacobian. -/
theorem planarJacobian_eq_fderiv_perpGrad2D :
    planarJacobian ψ q x = fderiv ℝ q x (TauCeti.PDE.perpGrad2D ψ x) := by
  rw [perpGrad2D_eq_planarVec, planarVec_eq_smul_add_smul, map_add, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul, ← scalarPartialX_def, ← scalarPartialY_def, planarJacobian_def]; ring
end PlanarJacobian

/-- Vanishing of the Jacobian $J(\psi, c \bullet \psi)(x) = 0$. -/
@[simp, grind =] theorem planarJacobian_const_smul_self (c : ℝ)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarJacobian ψ (c • ψ) x = 0 := by
  rw [planarJacobian_def, scalarPartialX_const_smul, scalarPartialY_const_smul]; ring
/-- Vanishing of the Jacobian $J(\psi, c \psi)(x) = 0$ when $q$ is a scalar multiple of $\psi$. -/
@[simp] theorem planarJacobian_const_mul_self (c : ℝ)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarJacobian ψ (fun y ↦ c * ψ y) x = 0 := planarJacobian_const_smul_self c ψ x

/-! ### 4. Two-Layer QG Potential Vorticities, Modes, Parameters, and Periodic Wave Solutions -/

section LayerPV
variable (δ Ld : ℝ) (ψ₁ ψ₂ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2))
/-- Upper-layer quasi-geostrophic potential vorticity
$q_1(x) = \Delta \psi_1(x) + \frac{\psi_2(x) - \psi_1(x)}{(1 + \delta) L_d^2}$. -/
def qgLayer1PV : ℝ := Δ ψ₁ x + (ψ₂ x - ψ₁ x) / ((1 + δ) * Ld ^ 2)
theorem qgLayer1PV_def : qgLayer1PV δ Ld ψ₁ ψ₂ x = Δ ψ₁ x + (ψ₂ x - ψ₁ x) / ((1 + δ) * Ld ^ 2) := by
  rfl
/-- Lower-layer quasi-geostrophic potential vorticity
$q_2(x) = \Delta \psi_2(x) + \frac{\delta (\psi_1(x) - \psi_2(x))}{(1 + \delta) L_d^2}$. -/
def qgLayer2PV : ℝ := Δ ψ₂ x + δ * (ψ₁ x - ψ₂ x) / ((1 + δ) * Ld ^ 2)
theorem qgLayer2PV_def :
    qgLayer2PV δ Ld ψ₁ ψ₂ x = Δ ψ₂ x + δ * (ψ₁ x - ψ₂ x) / ((1 + δ) * Ld ^ 2) := by rfl
end LayerPV

/-- **Barotropic potential-vorticity mode identity.** Depth-weighted combination of upper and lower
layer PVs cancels the baroclinic stretching term and equals the pure Laplacian of the barotropic
stream function $\psi_{\mathrm{bt}} = (\delta \psi_1 + \psi_2) / (1 + \delta)$. -/
theorem qgBarotropicPV_eq_laplacian {δ Ld : ℝ}
    {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hψ₁ : ContDiffAt ℝ 2 ψ₁ x) (hψ₂ : ContDiffAt ℝ 2 ψ₂ x) :
    (δ * qgLayer1PV δ Ld ψ₁ ψ₂ x + qgLayer2PV δ Ld ψ₁ ψ₂ x) / (1 + δ) =
      Δ (fun y ↦ (δ * ψ₁ y + ψ₂ y) / (1 + δ)) x := by
  have hδψ₁ : ContDiffAt ℝ 2 (δ • ψ₁) x := hψ₁.const_smul δ
  have hsum : ContDiffAt ℝ 2 (δ • ψ₁ + ψ₂) x := hδψ₁.add hψ₂
  have hfun : (fun y ↦ (δ * ψ₁ y + ψ₂ y) / (1 + δ)) = (1 + δ)⁻¹ • (δ • ψ₁ + ψ₂) := by
    ext y; simp [div_eq_inv_mul]
  rw [hfun, InnerProductSpace.laplacian_smul (1 + δ)⁻¹ hsum, hδψ₁.laplacian_add hψ₂,
    InnerProductSpace.laplacian_smul δ hψ₁, qgLayer1PV_def, qgLayer2PV_def]
  simp only [smul_eq_mul]; ring
/-- **Baroclinic potential-vorticity mode identity.** When $1 + \delta \ne 0$, the layer PV
difference equals the screened Helmholtz operator with deformation wavenumber $L_d^{-2}$ applied to
the baroclinic stream function $\psi_1 - \psi_2$:
$q_1 - q_2 = \Delta(\psi_1 - \psi_2) - (\psi_1 - \psi_2) / L_d^2$. -/
theorem qgBaroclinicPV_eq_laplacian_sub {δ Ld : ℝ}
    {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hψ₁ : ContDiffAt ℝ 2 ψ₁ x) (hψ₂ : ContDiffAt ℝ 2 ψ₂ x) (hδ : 1 + δ ≠ 0) :
    qgLayer1PV δ Ld ψ₁ ψ₂ x - qgLayer2PV δ Ld ψ₁ ψ₂ x =
      Δ (fun y ↦ ψ₁ y - ψ₂ y) x - (ψ₁ x - ψ₂ x) / Ld ^ 2 := by
  have hsub : (fun y ↦ ψ₁ y - ψ₂ y) = ψ₁ - ψ₂ := rfl
  rw [hsub, hψ₁.laplacian_sub hψ₂, qgLayer1PV_def, qgLayer2PV_def]
  have hstretch : (ψ₂ x - ψ₁ x) / ((1 + δ) * Ld ^ 2) -
      δ * (ψ₁ x - ψ₂ x) / ((1 + δ) * Ld ^ 2) = -(ψ₁ x - ψ₂ x) / Ld ^ 2 := by
    calc (ψ₂ x - ψ₁ x) / ((1 + δ) * Ld ^ 2) - δ * (ψ₁ x - ψ₂ x) / ((1 + δ) * Ld ^ 2)
        = ((1 + δ) * -(ψ₁ x - ψ₂ x)) / ((1 + δ) * Ld ^ 2) := by ring
      _ = -(ψ₁ x - ψ₂ x) / Ld ^ 2 := mul_div_mul_left _ _ hδ
  rw [neg_div] at hstretch; linarith
section MeanPVGrad
variable (δ Ld uBar₁ uBar₂ : ℝ)
/-- Upper-layer mean potential-vorticity gradient parameter
$\partial_y \overline{q}_1 = (\overline{u}_1 - \overline{u}_2) / ((1 + \delta) L_d^2)$. -/
def qgMeanPVGrad1 : ℝ := (uBar₁ - uBar₂) / ((1 + δ) * Ld ^ 2)
theorem qgMeanPVGrad1_def : qgMeanPVGrad1 δ Ld uBar₁ uBar₂ = (uBar₁ - uBar₂) / ((1 + δ) * Ld ^ 2) :=
  by rfl
/-- Lower-layer mean potential-vorticity gradient parameter
$\partial_y \overline{q}_2 = \delta (\overline{u}_2 - \overline{u}_1) / ((1 + \delta) L_d^2)$. -/
def qgMeanPVGrad2 : ℝ := δ * (uBar₂ - uBar₁) / ((1 + δ) * Ld ^ 2)
theorem qgMeanPVGrad2_def :
    qgMeanPVGrad2 δ Ld uBar₁ uBar₂ = δ * (uBar₂ - uBar₁) / ((1 + δ) * Ld ^ 2) := by rfl
/-- Depth-weighted barotropic cancellation
$\delta\,\partial_y \overline{q}_1 + \partial_y \overline{q}_2 = 0$ of the mean PV gradients. -/
theorem qgMeanPVGrad_barotropic_eq_zero :
    δ * qgMeanPVGrad1 δ Ld uBar₁ uBar₂ + qgMeanPVGrad2 δ Ld uBar₁ uBar₂ = 0 := by
  rw [qgMeanPVGrad1_def, qgMeanPVGrad2_def]; ring
end MeanPVGrad

/-- Meridional derivative of upper- and lower-layer PV for the uniform zonal background stream
functions $\overline{\psi}_i(x) = -\overline{u}_i x_1$ recovers `qgMeanPVGrad1` and
`qgMeanPVGrad2`. -/
theorem scalarPartialY_qgLayerPV_zonalBackground (δ Ld uBar₁ uBar₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    scalarPartialY (qgLayer1PV δ Ld (fun y ↦ -uBar₁ * y 1) (fun y ↦ -uBar₂ * y 1)) x =
      qgMeanPVGrad1 δ Ld uBar₁ uBar₂ ∧
    scalarPartialY (qgLayer2PV δ Ld (fun y ↦ -uBar₁ * y 1) (fun y ↦ -uBar₂ * y 1)) x =
      qgMeanPVGrad2 δ Ld uBar₁ uBar₂ := by
  have hlin_lap : ∀ c : ℝ, ∀ z : EuclideanSpace ℝ (Fin 2),
      Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ c * y 1) z = 0 := fun c z ↦ by
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := c • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    have hL : (fun y : EuclideanSpace ℝ (Fin 2) ↦ c * y 1) = ⇑L := by ext y; simp [L]
    have hf1 : fderiv ℝ (⇑L) = fun _ ↦ L := funext fun _ ↦ L.fderiv
    rw [hL, TauCeti.laplacian_eq_traceL, hf1, fderiv_fun_const, Pi.zero_apply, map_zero]
  have hq1 : qgLayer1PV δ Ld (fun y ↦ -uBar₁ * y 1) (fun y ↦ -uBar₂ * y 1) =
      fun y ↦ qgMeanPVGrad1 δ Ld uBar₁ uBar₂ * y 1 := by
    ext y; rw [qgLayer1PV_def, hlin_lap (-uBar₁) y, qgMeanPVGrad1_def]; ring
  have hq2 : qgLayer2PV δ Ld (fun y ↦ -uBar₁ * y 1) (fun y ↦ -uBar₂ * y 1) =
      fun y ↦ qgMeanPVGrad2 δ Ld uBar₁ uBar₂ * y 1 := by
    ext y; rw [qgLayer2PV_def, hlin_lap (-uBar₂) y, qgMeanPVGrad2_def]; ring
  have hpy : ∀ a : ℝ, scalarPartialY (fun y : EuclideanSpace ℝ (Fin 2) ↦ a * y 1) x = a := by
    intro a
    have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ a * y 1)
        (a • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x)).const_mul a
    rw [scalarPartialY_def, hd.fderiv]; simp
  rw [hq1, hq2, hpy, hpy]; exact ⟨rfl, rfl⟩
/-- **Table 1 mean potential-vorticity gradient consistency.** With $\overline{u}_1 = 2.58$,
$\overline{u}_2 = 1.032$, $\delta = 0.8$, and $L_d = 5.7$, `qgMeanPVGrad1` and `qgMeanPVGrad2`
match the four-decimal Table 1 entries $0.0265$ and $-0.0212$ within $10^{-4}$. -/
theorem table1_qgMeanPVGrad_approx :
    |qgMeanPVGrad1 (4 / 5) (57 / 10) (258 / 100) (1032 / 1000) - 265 / 10000| < 1 / 10000 ∧
    |qgMeanPVGrad2 (4 / 5) (57 / 10) (258 / 100) (1032 / 1000) - (-212 / 10000)| < 1 / 10000 := by
  rw [qgMeanPVGrad1_def, qgMeanPVGrad2_def]; norm_num
/-- Barotropic Ekman bottom-drag decay rate $R_2 = f_0 d_{\mathrm{Ekman}} / (2 H_2)$. -/
def ekmanDecayRate (f₀ dEkman H₂ : ℝ) : ℝ := f₀ * dEkman / (2 * H₂)
theorem ekmanDecayRate_def (f₀ dEkman H₂ : ℝ) :
    ekmanDecayRate f₀ dEkman H₂ = f₀ * dEkman / (2 * H₂) := by rfl
/-- Strict positivity of `ekmanDecayRate` when $f_0 > 0$, $d_{\mathrm{Ekman}} > 0$, and
$H_2 > 0$. -/
theorem ekmanDecayRate_pos {f₀ dEkman H₂ : ℝ}
    (hf₀ : 0 < f₀) (hd : 0 < dEkman) (hH₂ : 0 < H₂) : 0 < ekmanDecayRate f₀ dEkman H₂ := by
  rw [ekmanDecayRate_def]; positivity
/-- Spatial double periodicity on the square $[0, L)^2 \subseteq \mathbb{R}^2$ along both
coordinate axes. -/
def IsDoublyPeriodic {α : Type*} (L : ℝ) (f : EuclideanSpace ℝ (Fin 2) → α) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin 2), f (x + L • planarBasisX) = f x ∧ f (x + L • planarBasisY) = f x
theorem isDoublyPeriodic_def {α : Type*} (L : ℝ) (f : EuclideanSpace ℝ (Fin 2) → α) :
    IsDoublyPeriodic L f = (∀ x : EuclideanSpace ℝ (Fin 2),
      f (x + L • planarBasisX) = f x ∧ f (x + L • planarBasisY) = f x) := by rfl
@[simp, grind =] theorem isDoublyPeriodic_iff {α : Type*} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → α} :
    IsDoublyPeriodic L f ↔ ∀ x : EuclideanSpace ℝ (Fin 2),
      f (x + L • planarBasisX) = f x ∧ f (x + L • planarBasisY) = f x := by rfl
section TwoLayerQGPDE
variable (L δ Ld uBar₁ uBar₂ R₂ : ℝ) (ψ₁ ψ₂ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
/-- Classical inviscid (`ssd = 0`) solution predicate for the two-layer quasi-geostrophic PDE
system on the doubly periodic square domain of side length $L$:
$\partial_t q_1 + \overline{u}_1 \partial_x q_1 + (\partial_y \overline{q}_1) \partial_x \psi_1 +
J(\psi_1, q_1) = 0$ and
$\partial_t q_2 + \overline{u}_2 \partial_x q_2 + (\partial_y \overline{q}_2) \partial_x \psi_2 +
J(\psi_2, q_2) = -R_2 \Delta \psi_2$. -/
def IsClassicalTwoLayerQG : Prop :=
  ∀ t : ℝ, ContDiff ℝ 3 (ψ₁ t) ∧ ContDiff ℝ 3 (ψ₂ t) ∧
    IsDoublyPeriodic L (ψ₁ t) ∧ IsDoublyPeriodic L (ψ₂ t) ∧
    ∀ x : EuclideanSpace ℝ (Fin 2),
      (∃ dq₁ : ℝ, HasDerivAt (fun s ↦ qgLayer1PV δ Ld (ψ₁ s) (ψ₂ s) x) dq₁ t ∧
        dq₁ + uBar₁ * scalarPartialX (qgLayer1PV δ Ld (ψ₁ t) (ψ₂ t)) x +
          qgMeanPVGrad1 δ Ld uBar₁ uBar₂ * scalarPartialX (ψ₁ t) x +
          planarJacobian (ψ₁ t) (qgLayer1PV δ Ld (ψ₁ t) (ψ₂ t)) x = 0) ∧
      (∃ dq₂ : ℝ, HasDerivAt (fun s ↦ qgLayer2PV δ Ld (ψ₁ s) (ψ₂ s) x) dq₂ t ∧
        dq₂ + uBar₂ * scalarPartialX (qgLayer2PV δ Ld (ψ₁ t) (ψ₂ t)) x +
          qgMeanPVGrad2 δ Ld uBar₁ uBar₂ * scalarPartialX (ψ₂ t) x +
          planarJacobian (ψ₂ t) (qgLayer2PV δ Ld (ψ₁ t) (ψ₂ t)) x = -R₂ * Δ (ψ₂ t) x)
theorem isClassicalTwoLayerQG_def : IsClassicalTwoLayerQG L δ Ld uBar₁ uBar₂ R₂ ψ₁ ψ₂ =
    (∀ t : ℝ, ContDiff ℝ 3 (ψ₁ t) ∧ ContDiff ℝ 3 (ψ₂ t) ∧
      IsDoublyPeriodic L (ψ₁ t) ∧ IsDoublyPeriodic L (ψ₂ t) ∧
      ∀ x : EuclideanSpace ℝ (Fin 2),
        (∃ dq₁ : ℝ, HasDerivAt (fun s ↦ qgLayer1PV δ Ld (ψ₁ s) (ψ₂ s) x) dq₁ t ∧
          dq₁ + uBar₁ * scalarPartialX (qgLayer1PV δ Ld (ψ₁ t) (ψ₂ t)) x +
            qgMeanPVGrad1 δ Ld uBar₁ uBar₂ * scalarPartialX (ψ₁ t) x +
            planarJacobian (ψ₁ t) (qgLayer1PV δ Ld (ψ₁ t) (ψ₂ t)) x = 0) ∧
        (∃ dq₂ : ℝ, HasDerivAt (fun s ↦ qgLayer2PV δ Ld (ψ₁ s) (ψ₂ s) x) dq₂ t ∧
          dq₂ + uBar₂ * scalarPartialX (qgLayer2PV δ Ld (ψ₁ t) (ψ₂ t)) x +
            qgMeanPVGrad2 δ Ld uBar₁ uBar₂ * scalarPartialX (ψ₂ t) x +
            planarJacobian (ψ₂ t) (qgLayer2PV δ Ld (ψ₁ t) (ψ₂ t)) x = -R₂ * Δ (ψ₂ t) x)) := by rfl
end TwoLayerQGPDE
@[simp, grind =] theorem isClassicalTwoLayerQG_iff {L δ Ld uBar₁ uBar₂ R₂ : ℝ}
    {ψ₁ ψ₂ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsClassicalTwoLayerQG L δ Ld uBar₁ uBar₂ R₂ ψ₁ ψ₂ ↔
      ∀ t : ℝ, ContDiff ℝ 3 (ψ₁ t) ∧ ContDiff ℝ 3 (ψ₂ t) ∧
        IsDoublyPeriodic L (ψ₁ t) ∧ IsDoublyPeriodic L (ψ₂ t) ∧
        ∀ x : EuclideanSpace ℝ (Fin 2),
          (∃ dq₁ : ℝ, HasDerivAt (fun s ↦ qgLayer1PV δ Ld (ψ₁ s) (ψ₂ s) x) dq₁ t ∧
            dq₁ + uBar₁ * scalarPartialX (qgLayer1PV δ Ld (ψ₁ t) (ψ₂ t)) x +
              qgMeanPVGrad1 δ Ld uBar₁ uBar₂ * scalarPartialX (ψ₁ t) x +
              planarJacobian (ψ₁ t) (qgLayer1PV δ Ld (ψ₁ t) (ψ₂ t)) x = 0) ∧
          (∃ dq₂ : ℝ, HasDerivAt (fun s ↦ qgLayer2PV δ Ld (ψ₁ s) (ψ₂ s) x) dq₂ t ∧
            dq₂ + uBar₂ * scalarPartialX (qgLayer2PV δ Ld (ψ₁ t) (ψ₂ t)) x +
              qgMeanPVGrad2 δ Ld uBar₁ uBar₂ * scalarPartialX (ψ₂ t) x +
              planarJacobian (ψ₂ t) (qgLayer2PV δ Ld (ψ₁ t) (ψ₂ t)) x = -R₂ * Δ (ψ₂ t) x) := by rfl
/-- Smooth doubly periodic cellular barotropic QG stream-function wave
$\psi_{\mathrm{cell}}(A, L, U)(t, x) =
A \bigl(\cos((2\pi / L)(x_0 - U t)) + \cos((2\pi / L) x_1)\bigr)$. -/
def qgCellularWave (A L U t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  A * (Real.cos ((2 * Real.pi / L) * (x 0 - U * t)) + Real.cos ((2 * Real.pi / L) * x 1))
theorem qgCellularWave_def (A L U t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    qgCellularWave A L U t x =
      A * (Real.cos ((2 * Real.pi / L) * (x 0 - U * t)) +
        Real.cos ((2 * Real.pi / L) * x 1)) := by rfl
/-- `qgCellularWave A L U t` is smooth ($C^\infty$) on $\mathbb{R}^2$. -/
theorem contDiff_qgCellularWave (A L U t : ℝ) : ContDiff ℝ ⊤ (qgCellularWave A L U t) := by
  rw [funext (qgCellularWave_def A L U t)]
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (n := ⊤)
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff (n := ⊤)
  exact contDiff_const.mul
    ((Real.contDiff_cos.comp (contDiff_const.mul (hp0.sub contDiff_const))).add
      (Real.contDiff_cos.comp (contDiff_const.mul hp1)))
/-- For $L \ne 0$, `qgCellularWave A L U t` is doubly periodic on $[0, L)^2$. -/
theorem isDoublyPeriodic_qgCellularWave (A : ℝ) {L : ℝ} (hL : L ≠ 0) (U t : ℝ) :
    IsDoublyPeriodic L (qgCellularWave A L U t) := by
  intro x
  simp only [qgCellularWave_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    planarBasisX_apply_zero, planarBasisX_apply_one, planarBasisY_apply_zero,
    planarBasisY_apply_one, mul_one, mul_zero, add_zero]
  have hx0 : (2 * Real.pi / L) * (x 0 + L - U * t) =
      (2 * Real.pi / L) * (x 0 - U * t) + 2 * Real.pi := by field_simp; ring
  have hx1 : (2 * Real.pi / L) * (x 1 + L) = (2 * Real.pi / L) * x 1 + 2 * Real.pi := by field_simp
  rw [hx0, hx1, Real.cos_add_two_pi, Real.cos_add_two_pi]; exact ⟨rfl, rfl⟩
private lemma fderiv_qgCellularWave (A L U t : ℝ) :
    fderiv ℝ (qgCellularWave A L U t) = fun x ↦
      (-A * (2 * Real.pi / L) * Real.sin ((2 * Real.pi / L) * (x 0 - U * t))) •
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
      (-A * (2 * Real.pi / L) * Real.sin ((2 * Real.pi / L) * x 1)) •
        EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
  ext x v; set k := 2 * Real.pi / L
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x)
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x)
  have hc0 := (Real.hasDerivAt_cos _).comp_hasFDerivAt x ((hp0.sub_const (U * t)).const_mul k)
  have hc1 := (Real.hasDerivAt_cos _).comp_hasFDerivAt x (hp1.const_mul k)
  have hd := ((hc0.add hc1).const_mul A).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ qgCellularWave_def A L U t y)
  rw [hd.fderiv]; simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]; ring
private lemma sndFDeriv_qgCellularWave_apply (A L U t : ℝ) (x v w : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fderiv ℝ (qgCellularWave A L U t)) x v w =
      (-A * (2 * Real.pi / L) ^ 2 * Real.cos ((2 * Real.pi / L) * (x 0 - U * t))) * v 0 * w 0 +
      (-A * (2 * Real.pi / L) ^ 2 * Real.cos ((2 * Real.pi / L) * x 1)) * v 1 * w 1 := by
  set k := 2 * Real.pi / L
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x)
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x)
  have hs0 := ((Real.hasDerivAt_sin _).comp_hasFDerivAt x
    ((hp0.sub_const (U * t)).const_mul k)).const_mul (-A * k)
  have hs1 := ((Real.hasDerivAt_sin _).comp_hasFDerivAt x (hp1.const_mul k)).const_mul (-A * k)
  have hd2 := ((hs0.smul_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))).add
    (hs1.smul_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ congrFun (fderiv_qgCellularWave A L U t) z)
  rw [hd2.fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, EuclideanSpace.coe_proj,
    smul_eq_mul]; ring
/-- **Helmholtz eigenfunction property of `qgCellularWave`**:
$\Delta \psi_{\mathrm{cell}}(t, x) = -(2\pi / L)^2 \psi_{\mathrm{cell}}(t, x)$. -/
theorem laplacian_qgCellularWave (A L U t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (qgCellularWave A L U t) x = -(2 * Real.pi / L) ^ 2 * qgCellularWave A L U t x := by
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis (qgCellularWave A L U t)
    (EuclideanSpace.basisFun (Fin 2) ℝ)) x]
  simp only [Fin.sum_univ_two, Fin.isValue, EuclideanSpace.basisFun_apply, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, ← planarBasisX_def, ← planarBasisY_def,
    sndFDeriv_qgCellularWave_apply, planarBasisX_apply_zero, planarBasisX_apply_one,
    planarBasisY_apply_zero, planarBasisY_apply_one, qgCellularWave_def]; ring
/-- **Non-degenerate smooth periodic classical solution of the two-layer QG equations.** For every
domain period $L \ne 0$, layer-depth ratio $\delta$, deformation radius $L_d$, uniform zonal flow
$U$, and wave amplitude $A$, the equal-layer cellular wave $(\psi_{\mathrm{cell}},
\psi_{\mathrm{cell}})$ solves `IsClassicalTwoLayerQG L δ Ld U U 0`. -/
theorem isClassicalTwoLayerQG_qgCellularWave (A : ℝ) {L : ℝ} (hL : L ≠ 0) (δ Ld U : ℝ) :
    IsClassicalTwoLayerQG L δ Ld U U 0 (qgCellularWave A L U) (qgCellularWave A L U) := by
  rw [isClassicalTwoLayerQG_iff]; intro t
  set k := 2 * Real.pi / L
  have hcd3 : ContDiff ℝ 3 (qgCellularWave A L U t) :=
    (contDiff_qgCellularWave A L U t).of_le le_top
  have hper := isDoublyPeriodic_qgCellularWave A hL U t
  have hq1_eq : ∀ s, qgLayer1PV δ Ld (qgCellularWave A L U s) (qgCellularWave A L U s) =
      fun y ↦ -k ^ 2 * qgCellularWave A L U s y := fun s ↦ by
    ext y; rw [qgLayer1PV_def, sub_self, zero_div, add_zero, laplacian_qgCellularWave]
  have hq2_eq : ∀ s, qgLayer2PV δ Ld (qgCellularWave A L U s) (qgCellularWave A L U s) =
      fun y ↦ -k ^ 2 * qgCellularWave A L U s y := fun s ↦ by
    ext y; rw [qgLayer2PV_def, sub_self, mul_zero, zero_div, add_zero, laplacian_qgCellularWave]
  refine ⟨hcd3, hcd3, hper, hper, fun x ↦ ?_⟩
  have hdt_ψ : HasDerivAt (fun s ↦ qgCellularWave A L U s x)
      (A * k * U * Real.sin (k * (x 0 - U * t))) t := by
    have hin : HasDerivAt (fun s : ℝ ↦ k * (x 0 - U * s)) (k * (0 - U * 1)) t :=
      ((hasDerivAt_const t (x 0)).sub ((hasDerivAt_id t).const_mul U)).const_mul k
    have hcos := ((Real.hasDerivAt_cos _).comp t hin).add (hasDerivAt_const t (Real.cos (k * x 1)))
    convert hcos.const_mul A using 1
    · ext s; exact qgCellularWave_def A L U s x
    · ring
  set dq := -k ^ 2 * (A * k * U * Real.sin (k * (x 0 - U * t)))
  have hdq : HasDerivAt (fun s ↦ -k ^ 2 * qgCellularWave A L U s x) dq t :=
    hdt_ψ.const_mul (-k ^ 2)
  have hpx_ψ : scalarPartialX (qgCellularWave A L U t) x =
      -A * k * Real.sin (k * (x 0 - U * t)) := by
    rw [scalarPartialX_def, fderiv_qgCellularWave]; simp [k]
  have hpde : dq + U * scalarPartialX (fun y ↦ -k ^ 2 * qgCellularWave A L U t y) x = 0 := by
    rw [scalarPartialX_const_mul, hpx_ψ]; ring
  have hgrad1 : qgMeanPVGrad1 δ Ld U U = 0 := by simp [qgMeanPVGrad1_def]
  have hgrad2 : qgMeanPVGrad2 δ Ld U U = 0 := by simp [qgMeanPVGrad2_def]
  refine ⟨⟨dq, by rw [funext fun s ↦ congrFun (hq1_eq s) x]; exact hdq, ?_⟩,
    ⟨dq, by rw [funext fun s ↦ congrFun (hq2_eq s) x]; exact hdq, ?_⟩⟩
  · rw [hq1_eq t, hgrad1, zero_mul, add_zero, planarJacobian_const_mul_self, add_zero]; exact hpde
  · rw [hq2_eq t, hgrad2, zero_mul, add_zero, planarJacobian_const_mul_self, add_zero, neg_zero,
      zero_mul]
    exact hpde
/-- **Vortical eddy core vs. hyperbolic saddle in the periodic QG cellular wave.** At $t = 0$, the
origin $x = 0$ is a vortical core with $\mathrm{OW} = -4 A^2 (2\pi / L)^4$ ($< 0$ when $A \ne 0$
and $L \ne 0$), while the half-period saddle $(L / 2, 0)$ (for $L \ne 0$) has
$\mathrm{OW} = +4 A^2 (2\pi / L)^4$ ($> 0$ when $A \ne 0$). -/
theorem okuboWeiss_perpGrad2D_qgCellularWave_core_and_saddle
    (A : ℝ) {L : ℝ} (hL : L ≠ 0) (U : ℝ) :
    okuboWeiss (TauCeti.PDE.perpGrad2D (qgCellularWave A L U 0)) 0 =
      -4 * A ^ 2 * (2 * Real.pi / L) ^ 4 ∧
    okuboWeiss (TauCeti.PDE.perpGrad2D (qgCellularWave A L U 0)) (planarVec (L / 2) 0) =
      4 * A ^ 2 * (2 * Real.pi / L) ^ 4 := by
  have hcd2 : ContDiff ℝ 2 (qgCellularWave A L U 0) :=
    (contDiff_qgCellularWave A L U 0).of_le le_top
  refine ⟨?_, ?_⟩
  · rw [okuboWeiss_perpGrad2D_eq hcd2 0]
    simp only [sndFDeriv_qgCellularWave_apply, PiLp.zero_apply, planarBasisX_apply_zero,
      planarBasisX_apply_one, planarBasisY_apply_zero, planarBasisY_apply_one, mul_zero,
      sub_zero, Real.cos_zero]; ring
  · rw [okuboWeiss_perpGrad2D_eq hcd2 (planarVec (L / 2) 0)]
    simp only [sndFDeriv_qgCellularWave_apply, planarVec_apply_zero, planarVec_apply_one,
      planarBasisX_apply_zero, planarBasisX_apply_one, planarBasisY_apply_zero,
      planarBasisY_apply_one, mul_zero, sub_zero, Real.cos_zero]
    have hpi : 2 * Real.pi / L * (L / 2) = Real.pi := by field_simp
    rw [hpi, Real.cos_pi]; ring
end Papers.arxiv_2405_12342

end
