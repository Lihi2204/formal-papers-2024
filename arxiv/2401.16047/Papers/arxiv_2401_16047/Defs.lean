module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Alcántara-Ávila, Luis Miguel
   García-Raffi, Sergio Hoyas, Martin Oberlack, "Validation of symmetry-induced high moment
   velocity and temperature scaling laws in a turbulent channel flow", arXiv:2401.16047 (v1),
   https://arxiv.org/abs/2401.16047v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.IncompressibleVorticity.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Governing Equations, Reynolds Averaging, and Multi-Point Correlations

Core definitions for the formalization of Alcántara-Ávila, García-Raffi, Hoyas, and Oberlack
(`arXiv:2401.16047v1`), covering the incompressible Navier–Stokes and passive-scalar thermal
energy PDEs on `IncompressibleNavierStokes.Vec3` (`EuclideanSpace ℝ (Fin 3)`), the uniform
heat flux (UHF) transformed temperature, ensemble Reynolds averaging and fluctuations over a
probability space, two-point and $(n, m)$-order multi-point correlation (MPC) tensors, and the
linear MPC PDE hierarchy with its continuity equations.

Throughout, `Fin 3` coordinates correspond to the paper's $(x_1, x_2, x_3)$ via
`0 ↦ x_1` (streamwise), `1 ↦ x_2` (wall-normal), and `2 ↦ x_3` (spanwise).

## Main declarations

* `Papers.arxiv_2401_16047.coordDeriv`, `coordSecondDeriv`, `timeDeriv`: partial derivative
  operators along standard basis vectors and time.
* `Papers.arxiv_2401_16047.reynoldsTau`, `prandtlNumber`, `pecletTau`: dimensionless friction
  Reynolds, Prandtl, and friction Péclet numbers.
* `Papers.arxiv_2401_16047.IsClassicalThermalEnergyOn`,
  `Papers.arxiv_2401_16047.IsClassicalChannelSystem`: passive-scalar thermal energy PDE and
  coupled incompressible Navier–Stokes–energy system built on
  `TauCeti.PDE.IsClassicalNavierStokesOn`.
* `Papers.arxiv_2401_16047.transformedTemp`: UHF wall-referenced transformed temperature.
* `Papers.arxiv_2401_16047.ensembleAvg`, `fluctuation`, `twoPointFluctCorr`,
  `twoPointInstCorr`, `onePointFluctCorr`, `onePointInstCorr`: Reynolds decomposition and
  two-point correlations.
* `Papers.arxiv_2401_16047.mpcVelProd`, `mpcTempProd`, `mpcCorr`, `mpcVelCorr`, `mpcTempCorr`,
  `mpcPressCorr`: instantaneous $(n, m)$-order multi-point velocity–temperature and pressure
  correlation tensors.
* `Papers.arxiv_2401_16047.MPCHierarchy`, `SatisfiesMPCEq`, `SatisfiesNondimMPCEq`,
  `SatisfiesMPCCont1`, `SatisfiesMPCCont2`, `IsMPCSolution`: the linear MPC PDE hierarchy.

## Source correspondence

* Section 1 (`intro`, `thermal_symmetries_review.tex:103-107`, `sec4_2:535`): `reynoldsTau`,
  `prandtlNumber`, `pecletTau`.
* Section 2 (`sec2`, `thermal_symmetries_review.tex:124-243`): `IsClassicalThermalEnergyOn`,
  `IsClassicalChannelSystem`, `transformedTemp`, `ensembleAvg`, `fluctuation`,
  `twoPointFluctCorr`, `twoPointInstCorr`, `mpcCorr`, `mpcVelCorr`, `mpcTempCorr`,
  `mpcPressCorr`, `SatisfiesMPCEq`, `SatisfiesMPCCont1`, `SatisfiesMPCCont2`.
* Appendix A (`appA`, `thermal_symmetries_review.tex:669-672`): `SatisfiesNondimMPCEq`.

## Formalization Notes

* None in definitions; typographical index and sign discrepancies in derived equations are
  documented in `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_16047

open EuclideanSpace IncompressibleNavierStokes InnerProductSpace MeasureTheory Set TauCeti.PDE
open PaperLib.PDE
open scoped Gradient Laplacian

/-! ### 1. Coordinate partial derivatives and dimensionless parameters -/

section DerivativesAndNumbers

/-- First partial derivative of a scalar field `f : Vec3 → ℝ` along coordinate `k : Fin 3` at `x`,
defined as the Fréchet derivative evaluated on the standard basis vector `single k 1`. -/
def coordDeriv (f : Vec3 → ℝ) (k : Fin 3) (x : Vec3) : ℝ :=
  fderiv ℝ f x (single k 1)

lemma coordDeriv_def (f : Vec3 → ℝ) (k : Fin 3) (x : Vec3) :
    coordDeriv f k x = fderiv ℝ f x (single k 1) := by rfl

@[simp, grind =]
lemma coordDeriv_apply (f : Vec3 → ℝ) (k : Fin 3) (x : Vec3) :
    coordDeriv f k x = fderiv ℝ f x (single k 1) := by rfl

/-- Second pure partial derivative of a scalar field `f : Vec3 → ℝ` along coordinate `k : Fin 3`
at `x`. -/
def coordSecondDeriv (f : Vec3 → ℝ) (k : Fin 3) (x : Vec3) : ℝ :=
  coordDeriv (fun y ↦ coordDeriv f k y) k x

lemma coordSecondDeriv_def (f : Vec3 → ℝ) (k : Fin 3) (x : Vec3) :
    coordSecondDeriv f k x = coordDeriv (fun y ↦ coordDeriv f k y) k x := by rfl

@[simp, grind =]
lemma coordSecondDeriv_apply (f : Vec3 → ℝ) (k : Fin 3) (x : Vec3) :
    coordSecondDeriv f k x =
      fderiv ℝ (fun y ↦ fderiv ℝ f y (single k 1)) x (single k 1) := by rfl

/-- Temporal derivative of a scalar spacetime field `f : Vec3 → ℝ → ℝ` at `(x, t)`. -/
def timeDeriv (f : Vec3 → ℝ → ℝ) (x : Vec3) (t : ℝ) : ℝ :=
  deriv (fun s ↦ f x s) t

lemma timeDeriv_def (f : Vec3 → ℝ → ℝ) (x : Vec3) (t : ℝ) :
    timeDeriv f x t = deriv (fun s ↦ f x s) t := by rfl

@[simp, grind =]
lemma timeDeriv_apply (f : Vec3 → ℝ → ℝ) (x : Vec3) (t : ℝ) :
    timeDeriv f x t = deriv (fun s ↦ f x s) t := by rfl

/-- Coordinate-sum formula for `spatialDiv` in terms of `coordDeriv`. -/
theorem spatialDiv_eq_sum_coordDeriv (w : Vec3 → Vec3) (x : Vec3) :
    spatialDiv w x = ∑ k : Fin 3, coordDeriv (fun y ↦ w y k) k x := by
  rw [spatialDiv_apply]
  simp only [coordDeriv_apply]

/-- Coordinate-sum formula for the scalar Laplacian on `Vec3` when `fderiv ℝ f` is differentiable
at `x`. -/
theorem laplacian_eq_sum_coordSecondDeriv {f : Vec3 → ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) x) :
    Δ f x = ∑ k : Fin 3, coordSecondDeriv f k x := by
  let b := basisFun (Fin 3) ℝ
  have hb : ∀ k : Fin 3, b k = single k (1 : ℝ) := fun k ↦ by simp [b]
  simpa [coordSecondDeriv_apply, hb] using TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hf

/-- Friction Reynolds number $\mathrm{Re}_\tau = h u_\tau / \nu$. -/
def reynoldsTau (h uTau nu : ℝ) : ℝ := h * uTau / nu

lemma reynoldsTau_def (h uTau nu : ℝ) : reynoldsTau h uTau nu = h * uTau / nu := by rfl

@[simp, grind =]
lemma reynoldsTau_apply (h uTau nu : ℝ) : reynoldsTau h uTau nu = h * uTau / nu := by rfl

/-- Prandtl number $\mathrm{Pr} = \nu / \alpha$. -/
def prandtlNumber (nu alpha : ℝ) : ℝ := nu / alpha

lemma prandtlNumber_def (nu alpha : ℝ) : prandtlNumber nu alpha = nu / alpha := by rfl

@[simp, grind =]
lemma prandtlNumber_apply (nu alpha : ℝ) : prandtlNumber nu alpha = nu / alpha := by rfl

/-- Friction Péclet number $\mathrm{Pe}_\tau = \mathrm{Re}_\tau \, \mathrm{Pr}$. -/
def pecletTau (reTau pr : ℝ) : ℝ := reTau * pr

lemma pecletTau_def (reTau pr : ℝ) : pecletTau reTau pr = reTau * pr := by rfl

@[simp, grind =]
lemma pecletTau_apply (reTau pr : ℝ) : pecletTau reTau pr = reTau * pr := by rfl

/-- Identity $\mathrm{Pe}_\tau = h u_\tau / \alpha$ when kinematic viscosity $\nu \ne 0$. -/
theorem pecletTau_reynolds_prandtl {h uTau nu alpha : ℝ} (hnu : nu ≠ 0) :
    pecletTau (reynoldsTau h uTau nu) (prandtlNumber nu alpha) = h * uTau / alpha := by
  simp only [pecletTau_apply, reynoldsTau_apply, prandtlNumber_apply]
  field_simp

end DerivativesAndNumbers

/-! ### 2. Passive-scalar thermal energy PDE and coupled fluid–thermal system -/

section GoverningEquations

/-- Classical solution predicate for the passive-scalar thermal energy equation
$\partial_t \Theta + \sum_k U_k \partial_{x_k} \Theta - \alpha \Delta \Theta = 0$ on
$I \times \Omega \subseteq \mathbb{R} \times \mathrm{Vec3}$. -/
def IsClassicalThermalEnergyOn (alpha : ℝ) (I : Set ℝ) (Ω : Set Vec3)
    (u : Vec3 → ℝ → Vec3) (theta : Vec3 → ℝ → ℝ) : Prop :=
  ∀ t ∈ I,
    ContDiffOn ℝ 2 (fun x ↦ theta x t) Ω ∧
    ∀ x ∈ Ω,
      DifferentiableAt ℝ (fun s ↦ theta x s) t ∧
      timeDeriv theta x t + (∑ k : Fin 3, u x t k * coordDeriv (fun y ↦ theta y t) k x) -
        alpha * Δ (fun y ↦ theta y t) x = 0

lemma isClassicalThermalEnergyOn_def (alpha : ℝ) (I : Set ℝ) (Ω : Set Vec3)
    (u : Vec3 → ℝ → Vec3) (theta : Vec3 → ℝ → ℝ) :
    IsClassicalThermalEnergyOn alpha I Ω u theta =
      (∀ t ∈ I,
        ContDiffOn ℝ 2 (fun x ↦ theta x t) Ω ∧
        ∀ x ∈ Ω,
          DifferentiableAt ℝ (fun s ↦ theta x s) t ∧
          timeDeriv theta x t +
            (∑ k : Fin 3, u x t k * coordDeriv (fun y ↦ theta y t) k x) -
            alpha * Δ (fun y ↦ theta y t) x = 0) := by rfl

@[grind =]
lemma isClassicalThermalEnergyOn_iff {alpha : ℝ} {I : Set ℝ} {Ω : Set Vec3}
    {u : Vec3 → ℝ → Vec3} {theta : Vec3 → ℝ → ℝ} :
    IsClassicalThermalEnergyOn alpha I Ω u theta ↔
      ∀ t ∈ I,
        ContDiffOn ℝ 2 (fun x ↦ theta x t) Ω ∧
        ∀ x ∈ Ω,
          DifferentiableAt ℝ (fun s ↦ theta x s) t ∧
          timeDeriv theta x t +
            (∑ k : Fin 3, u x t k * coordDeriv (fun y ↦ theta y t) k x) -
            alpha * Δ (fun y ↦ theta y t) x = 0 := by exact Iff.rfl

/-- Domain monotonicity for `IsClassicalThermalEnergyOn`. -/
theorem IsClassicalThermalEnergyOn.mono {alpha : ℝ} {I₁ I₂ : Set ℝ} {Ω₁ Ω₂ : Set Vec3}
    {u : Vec3 → ℝ → Vec3} {theta : Vec3 → ℝ → ℝ}
    (h : IsClassicalThermalEnergyOn alpha I₂ Ω₂ u theta)
    (hI : I₁ ⊆ I₂) (hΩ : Ω₁ ⊆ Ω₂) :
    IsClassicalThermalEnergyOn alpha I₁ Ω₁ u theta := by
  intro t ht
  obtain ⟨hcd, hpde⟩ := (isClassicalThermalEnergyOn_iff.mp h) t (hI ht)
  exact ⟨hcd.mono hΩ, fun x hx ↦ hpde x (hΩ hx)⟩

/-- Spatial $C^2$ regularity of temperature slice `theta · t` on `Ω`. -/
theorem IsClassicalThermalEnergyOn.contDiffOn {alpha : ℝ} {I : Set ℝ} {Ω : Set Vec3}
    {u : Vec3 → ℝ → Vec3} {theta : Vec3 → ℝ → ℝ}
    (h : IsClassicalThermalEnergyOn alpha I Ω u theta) {t : ℝ} (ht : t ∈ I) :
    ContDiffOn ℝ 2 (fun x ↦ theta x t) Ω :=
  ((isClassicalThermalEnergyOn_iff.mp h) t ht).1

/-- Temporal differentiability of `s ↦ theta x s` at `t ∈ I` for `x ∈ Ω`. -/
theorem IsClassicalThermalEnergyOn.differentiableAt_time {alpha : ℝ} {I : Set ℝ} {Ω : Set Vec3}
    {u : Vec3 → ℝ → Vec3} {theta : Vec3 → ℝ → ℝ}
    (h : IsClassicalThermalEnergyOn alpha I Ω u theta)
    {t : ℝ} (ht : t ∈ I) {x : Vec3} (hx : x ∈ Ω) :
    DifferentiableAt ℝ (fun s ↦ theta x s) t :=
  (((isClassicalThermalEnergyOn_iff.mp h) t ht).2 x hx).1

/-- Pointwise thermal energy PDE identity at `(x, t) ∈ Ω × I`. -/
theorem IsClassicalThermalEnergyOn.energy_eq {alpha : ℝ} {I : Set ℝ} {Ω : Set Vec3}
    {u : Vec3 → ℝ → Vec3} {theta : Vec3 → ℝ → ℝ}
    (h : IsClassicalThermalEnergyOn alpha I Ω u theta)
    {t : ℝ} (ht : t ∈ I) {x : Vec3} (hx : x ∈ Ω) :
    timeDeriv theta x t + (∑ k : Fin 3, u x t k * coordDeriv (fun y ↦ theta y t) k x) -
      alpha * Δ (fun y ↦ theta y t) x = 0 :=
  (((isClassicalThermalEnergyOn_iff.mp h) t ht).2 x hx).2

/-- Coupled classical incompressible Navier–Stokes and passive-scalar thermal energy system on
$I \times \Omega \subseteq \mathbb{R} \times \mathrm{Vec3}$, reusing
`TauCeti.PDE.IsClassicalNavierStokesOn` with kinematic pressure $P = p / \rho$ and zero body
force. -/
def IsClassicalChannelSystem (nu alpha : ℝ) (I : Set ℝ) (Ω : Set Vec3)
    (u : Vec3 → ℝ → Vec3) (p theta : Vec3 → ℝ → ℝ) : Prop :=
  IsClassicalNavierStokesOn nu 0 I Ω (fun z ↦ u z.2 z.1) (fun z ↦ p z.2 z.1) ∧
  IsClassicalThermalEnergyOn alpha I Ω u theta

lemma isClassicalChannelSystem_def (nu alpha : ℝ) (I : Set ℝ) (Ω : Set Vec3)
    (u : Vec3 → ℝ → Vec3) (p theta : Vec3 → ℝ → ℝ) :
    IsClassicalChannelSystem nu alpha I Ω u p theta =
      (IsClassicalNavierStokesOn nu 0 I Ω (fun z ↦ u z.2 z.1) (fun z ↦ p z.2 z.1) ∧
       IsClassicalThermalEnergyOn alpha I Ω u theta) := by rfl

@[grind =]
lemma isClassicalChannelSystem_iff {nu alpha : ℝ} {I : Set ℝ} {Ω : Set Vec3}
    {u : Vec3 → ℝ → Vec3} {p theta : Vec3 → ℝ → ℝ} :
    IsClassicalChannelSystem nu alpha I Ω u p theta ↔
      IsClassicalNavierStokesOn nu 0 I Ω (fun z ↦ u z.2 z.1) (fun z ↦ p z.2 z.1) ∧
      IsClassicalThermalEnergyOn alpha I Ω u theta := by exact Iff.rfl

/-- Navier–Stokes component of `IsClassicalChannelSystem`. -/
theorem IsClassicalChannelSystem.navierStokes {nu alpha : ℝ} {I : Set ℝ} {Ω : Set Vec3}
    {u : Vec3 → ℝ → Vec3} {p theta : Vec3 → ℝ → ℝ}
    (hsys : IsClassicalChannelSystem nu alpha I Ω u p theta) :
    IsClassicalNavierStokesOn nu 0 I Ω (fun z ↦ u z.2 z.1) (fun z ↦ p z.2 z.1) :=
  (isClassicalChannelSystem_iff.mp hsys).1

/-- Passive-scalar energy component of `IsClassicalChannelSystem`. -/
theorem IsClassicalChannelSystem.thermalEnergy {nu alpha : ℝ} {I : Set ℝ} {Ω : Set Vec3}
    {u : Vec3 → ℝ → Vec3} {p theta : Vec3 → ℝ → ℝ}
    (hsys : IsClassicalChannelSystem nu alpha I Ω u p theta) :
    IsClassicalThermalEnergyOn alpha I Ω u theta :=
  (isClassicalChannelSystem_iff.mp hsys).2

/-- Bridge from `IsClassicalNavierStokes3D` with unit density ($\rho = 1$, i.e. kinematic pressure
$P = p / \rho$) and `IsClassicalThermalEnergyOn` on `Set.univ` to `IsClassicalChannelSystem`. -/
theorem isClassicalChannelSystem_univ_iff {nu alpha : ℝ} {I : Set ℝ}
    {u : Vec3 → ℝ → Vec3} {p theta : Vec3 → ℝ → ℝ} :
    IsClassicalChannelSystem nu alpha I univ u p theta ↔
      IsClassicalNavierStokes3D 1 nu I u p ∧
      IsClassicalThermalEnergyOn alpha I univ u theta := by
  rw [isClassicalChannelSystem_iff,
    isClassicalNavierStokes3D_iff_isClassicalNavierStokesOn zero_lt_one]
  simp

/-- Pointwise velocity divergence vanishes for a classical fluid–thermal solution. -/
theorem IsClassicalChannelSystem.pointwiseDiv_eq_zero {nu alpha : ℝ} {I : Set ℝ} {Ω : Set Vec3}
    {u : Vec3 → ℝ → Vec3} {p theta : Vec3 → ℝ → ℝ}
    (hsys : IsClassicalChannelSystem nu alpha I Ω u p theta)
    {t : ℝ} (ht : t ∈ I) {x : Vec3} (hx : x ∈ Ω) :
    pointwiseDiv (fun y ↦ u y t) x = 0 :=
  ((isClassicalChannelSystem_iff.mp hsys).1 t ht).2.1.pointwiseDiv_eq_zero hx

/-- Uniform heat flux (UHF) transformed temperature $\Theta_{tr}(x, t) = \langle \Theta_w
\rangle_{x_3}(x_1) - \Theta(x, t)$. -/
def transformedTemp (thetaWallAvg : ℝ → ℝ) (theta : Vec3 → ℝ → ℝ) (x : Vec3) (t : ℝ) : ℝ :=
  thetaWallAvg (x 0) - theta x t

lemma transformedTemp_def (thetaWallAvg : ℝ → ℝ) (theta : Vec3 → ℝ → ℝ) (x : Vec3) (t : ℝ) :
    transformedTemp thetaWallAvg theta x t = thetaWallAvg (x 0) - theta x t := by rfl

@[simp, grind =]
lemma transformedTemp_apply (thetaWallAvg : ℝ → ℝ) (theta : Vec3 → ℝ → ℝ) (x : Vec3) (t : ℝ) :
    transformedTemp thetaWallAvg theta x t = thetaWallAvg (x 0) - theta x t := by rfl

end GoverningEquations

/-! ### 3. Reynolds averaging and two-point correlations -/

section ReynoldsAveraging

variable {Ωp : Type*} [MeasureSpace Ωp]

/-- Ensemble (Reynolds) average $\overline{\Phi}(z) = \int \Phi(w, z)\,d\mu(w)$ over
a probability measure space $(\Omega_p, \mu)$. -/
def ensembleAvg (μ : Measure Ωp) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : Ωp → F) : F :=
  ∫ w, Φ w ∂μ

lemma ensembleAvg_def (μ : Measure Ωp) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : Ωp → F) : ensembleAvg μ Φ = ∫ w, Φ w ∂μ := by rfl

@[simp, grind =]
lemma ensembleAvg_apply (μ : Measure Ωp) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : Ωp → F) : ensembleAvg μ Φ = ∫ w, Φ w ∂μ := by rfl

/-- Fluctuation part $\phi(w) = \Phi(w) - \overline{\Phi}$ in the Reynolds
decomposition $\Phi = \overline{\Phi} + \phi$. -/
def fluctuation (μ : Measure Ωp) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : Ωp → F) (w : Ωp) : F :=
  Φ w - ensembleAvg μ Φ

lemma fluctuation_def (μ : Measure Ωp) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : Ωp → F) (w : Ωp) : fluctuation μ Φ w = Φ w - ensembleAvg μ Φ := by rfl

@[simp, grind =]
lemma fluctuation_apply (μ : Measure Ωp) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : Ωp → F) (w : Ωp) : fluctuation μ Φ w = Φ w - ensembleAvg μ Φ := by rfl

/-- Two-point velocity fluctuation correlation tensor
$R_{ij}(x, r, t) = \overline{u_i(x, t) u_j(x + r, t)}$. -/
def twoPointFluctCorr (μ : Measure Ωp) (u : Ωp → Vec3 → ℝ → Vec3)
    (i j : Fin 3) (x r : Vec3) (t : ℝ) : ℝ :=
  ensembleAvg μ fun w ↦
    fluctuation μ (fun w' ↦ u w' x t i) w * fluctuation μ (fun w' ↦ u w' (x + r) t j) w

@[simp, grind =]
lemma twoPointFluctCorr_apply (μ : Measure Ωp) (u : Ωp → Vec3 → ℝ → Vec3)
    (i j : Fin 3) (x r : Vec3) (t : ℝ) :
    twoPointFluctCorr μ u i j x r t =
      ensembleAvg μ fun w ↦
        fluctuation μ (fun w' ↦ u w' x t i) w * fluctuation μ (fun w' ↦ u w' (x + r) t j) w := by
  rfl

/-- Two-point instantaneous velocity correlation tensor
$H_{ij}(x, r, t) = \overline{U_i(x, t) U_j(x + r, t)}$. -/
def twoPointInstCorr (μ : Measure Ωp) (u : Ωp → Vec3 → ℝ → Vec3)
    (i j : Fin 3) (x r : Vec3) (t : ℝ) : ℝ :=
  ensembleAvg μ fun w ↦ u w x t i * u w (x + r) t j

@[simp, grind =]
lemma twoPointInstCorr_apply (μ : Measure Ωp) (u : Ωp → Vec3 → ℝ → Vec3)
    (i j : Fin 3) (x r : Vec3) (t : ℝ) :
    twoPointInstCorr μ u i j x r t =
      ensembleAvg μ fun w ↦ u w x t i * u w (x + r) t j := by rfl

/-- One-point fluctuation correlation $R^0_{ij}(x, t) = \overline{u_i(x, t) u_j(x, t)}$. -/
def onePointFluctCorr (μ : Measure Ωp) (u : Ωp → Vec3 → ℝ → Vec3)
    (i j : Fin 3) (x : Vec3) (t : ℝ) : ℝ :=
  twoPointFluctCorr μ u i j x 0 t

@[simp, grind =]
lemma onePointFluctCorr_apply (μ : Measure Ωp) (u : Ωp → Vec3 → ℝ → Vec3)
    (i j : Fin 3) (x : Vec3) (t : ℝ) :
    onePointFluctCorr μ u i j x t = twoPointFluctCorr μ u i j x 0 t := by rfl

/-- One-point instantaneous correlation $H^0_{ij}(x, t) = \overline{U_i(x, t) U_j(x, t)}$. -/
def onePointInstCorr (μ : Measure Ωp) (u : Ωp → Vec3 → ℝ → Vec3)
    (i j : Fin 3) (x : Vec3) (t : ℝ) : ℝ :=
  twoPointInstCorr μ u i j x 0 t

@[simp, grind =]
lemma onePointInstCorr_apply (μ : Measure Ωp) (u : Ωp → Vec3 → ℝ → Vec3)
    (i j : Fin 3) (x : Vec3) (t : ℝ) :
    onePointInstCorr μ u i j x t = twoPointInstCorr μ u i j x 0 t := by rfl

end ReynoldsAveraging

/-! ### 4. Multi-point correlation (MPC) tensors and PDE hierarchy -/

section MPCHierarchy

/-- Product $\prod_{c=0}^{n-1} U_{i_c}(x_c, t)$ of velocity components at $n$ points. -/
def mpcVelProd {n : ℕ} (u : Vec3 → ℝ → Vec3) (i : Fin n → Fin 3)
    (t : ℝ) (xv : Fin n → Vec3) : ℝ :=
  ∏ c : Fin n, u (xv c) t (i c)

@[simp, grind =]
lemma mpcVelProd_apply {n : ℕ} (u : Vec3 → ℝ → Vec3) (i : Fin n → Fin 3)
    (t : ℝ) (xv : Fin n → Vec3) :
    mpcVelProd u i t xv = ∏ c : Fin n, u (xv c) t (i c) := by rfl

/-- Product $\prod_{d=0}^{m-1} \Theta(y_d, t)$ of temperatures at $m$ points. -/
def mpcTempProd {m : ℕ} (theta : Vec3 → ℝ → ℝ) (t : ℝ) (xt : Fin m → Vec3) : ℝ :=
  ∏ d : Fin m, theta (xt d) t

@[simp, grind =]
lemma mpcTempProd_apply {m : ℕ} (theta : Vec3 → ℝ → ℝ) (t : ℝ) (xt : Fin m → Vec3) :
    mpcTempProd theta t xt = ∏ d : Fin m, theta (xt d) t := by rfl

variable {Ωp : Type*} [MeasureSpace Ωp]

/-- Instantaneous mixed velocity–temperature multi-point correlation
$H_{i_{\{n\}}\Theta_{\{m\}}}(t, x_v, x_\theta) =
\overline{\prod_{c=1}^n U_{i_c}(x_c, t) \prod_{d=1}^m \Theta(y_d, t)}$. -/
def mpcCorr (μ : Measure Ωp) (u : Ωp → Vec3 → ℝ → Vec3) (theta : Ωp → Vec3 → ℝ → ℝ)
    (n m : ℕ) (i : Fin n → Fin 3) (t : ℝ) (xv : Fin n → Vec3) (xt : Fin m → Vec3) : ℝ :=
  ensembleAvg μ fun w ↦ mpcVelProd (u w) i t xv * mpcTempProd (theta w) t xt

@[simp, grind =]
lemma mpcCorr_apply (μ : Measure Ωp) (u : Ωp → Vec3 → ℝ → Vec3) (theta : Ωp → Vec3 → ℝ → ℝ)
    (n m : ℕ) (i : Fin n → Fin 3) (t : ℝ) (xv : Fin n → Vec3) (xt : Fin m → Vec3) :
    mpcCorr μ u theta n m i t xv xt =
      ensembleAvg μ fun w ↦ mpcVelProd (u w) i t xv * mpcTempProd (theta w) t xt := by rfl

/-- Pure velocity multi-point correlation $H_{i_{\{n\}}}$ (case $m = 0$). -/
def mpcVelCorr (μ : Measure Ωp) (u : Ωp → Vec3 → ℝ → Vec3)
    (n : ℕ) (i : Fin n → Fin 3) (t : ℝ) (xv : Fin n → Vec3) : ℝ :=
  mpcCorr μ u (fun _ _ _ ↦ 1) n 0 i t xv Fin.elim0

@[simp, grind =]
lemma mpcVelCorr_apply (μ : Measure Ωp) (u : Ωp → Vec3 → ℝ → Vec3)
    (n : ℕ) (i : Fin n → Fin 3) (t : ℝ) (xv : Fin n → Vec3) :
    mpcVelCorr μ u n i t xv = ensembleAvg μ fun w ↦ mpcVelProd (u w) i t xv := by
  simp [mpcVelCorr, mpcCorr]

/-- Pure temperature multi-point correlation $H_{\Theta_{\{m\}}}$ (case $n = 0$). -/
def mpcTempCorr (μ : Measure Ωp) (theta : Ωp → Vec3 → ℝ → ℝ)
    (m : ℕ) (t : ℝ) (xt : Fin m → Vec3) : ℝ :=
  mpcCorr μ (fun _ _ _ ↦ 0) theta 0 m Fin.elim0 t Fin.elim0 xt

@[simp, grind =]
lemma mpcTempCorr_apply (μ : Measure Ωp) (theta : Ωp → Vec3 → ℝ → ℝ)
    (m : ℕ) (t : ℝ) (xt : Fin m → Vec3) :
    mpcTempCorr μ theta m t xt = ensembleAvg μ fun w ↦ mpcTempProd (theta w) t xt := by
  simp [mpcTempCorr, mpcCorr]

/-- Pressure–velocity–temperature multi-point correlation
$I_{i_{\{n-1\}}\Theta_{\{m\}}[a]_P}(t, x_v, x_\theta)$, replacing factor $U_{i_a}(x_a, t)$ with
$P(x_a, t)$ at velocity slot $a$. -/
def mpcPressCorr (μ : Measure Ωp) (u : Ωp → Vec3 → ℝ → Vec3)
    (p theta : Ωp → Vec3 → ℝ → ℝ) (n m : ℕ) (a : Fin n) (i : Fin n → Fin 3) (t : ℝ)
    (xv : Fin n → Vec3) (xt : Fin m → Vec3) : ℝ :=
  ensembleAvg μ fun w ↦
    p w (xv a) t *
      (∏ c ∈ Finset.univ.erase a, u w (xv c) t (i c)) *
      mpcTempProd (theta w) t xt

@[simp, grind =]
lemma mpcPressCorr_apply (μ : Measure Ωp) (u : Ωp → Vec3 → ℝ → Vec3)
    (p theta : Ωp → Vec3 → ℝ → ℝ) (n m : ℕ) (a : Fin n) (i : Fin n → Fin 3) (t : ℝ)
    (xv : Fin n → Vec3) (xt : Fin m → Vec3) :
    mpcPressCorr μ u p theta n m a i t xv xt =
      ensembleAvg μ fun w ↦
        p w (xv a) t *
          (∏ c ∈ Finset.univ.erase a, u w (xv c) t (i c)) *
          mpcTempProd (theta w) t xt := by rfl

/-- Abstract family of instantaneous mixed multi-point correlation tensors
$H_{i_{\{n\}}\Theta_{\{m\}}}$ and pressure correlation tensors
$I_{i_{\{n-1\}}\Theta_{\{m\}}[a]_P}$. -/
@[ext]
structure MPCHierarchy where
  /-- Mixed velocity–temperature correlation $H_{i_{\{n\}}\Theta_{\{m\}}}(t, x_v, x_\theta)$. -/
  H : (n m : ℕ) → (Fin n → Fin 3) → ℝ → (Fin n → Vec3) → (Fin m → Vec3) → ℝ
  /-- Pressure-inserted correlation $I_{i_{\{n-1\}}\Theta_{\{m\}}[a]_P}(t, x_v, x_\theta)$. -/
  I : (n m : ℕ) → Fin n → (Fin n → Fin 3) → ℝ → (Fin n → Vec3) → (Fin m → Vec3) → ℝ

/-- Construct the `MPCHierarchy` induced by an ensemble `(u, p, theta)` over `(Ωp, μ)`. -/
def ensembleMPCHierarchy (μ : Measure Ωp) (u : Ωp → Vec3 → ℝ → Vec3)
    (p theta : Ωp → Vec3 → ℝ → ℝ) : MPCHierarchy where
  H := mpcCorr μ u theta
  I := mpcPressCorr μ u p theta

@[simp, grind =]
lemma ensembleMPCHierarchy_H (μ : Measure Ωp) (u : Ωp → Vec3 → ℝ → Vec3)
    (p theta : Ωp → Vec3 → ℝ → ℝ) (n m : ℕ) (i : Fin n → Fin 3) (t : ℝ)
    (xv : Fin n → Vec3) (xt : Fin m → Vec3) :
    (ensembleMPCHierarchy μ u p theta).H n m i t xv xt =
      mpcCorr μ u theta n m i t xv xt := by rfl

@[simp, grind =]
lemma ensembleMPCHierarchy_I (μ : Measure Ωp) (u : Ωp → Vec3 → ℝ → Vec3)
    (p theta : Ωp → Vec3 → ℝ → ℝ) (n m : ℕ) (a : Fin n) (i : Fin n → Fin 3) (t : ℝ)
    (xv : Fin n → Vec3) (xt : Fin m → Vec3) :
    (ensembleMPCHierarchy μ u p theta).I n m a i t xv xt =
      mpcPressCorr μ u p theta n m a i t xv xt := by rfl

/-- Single velocity-slot evolution summand at $a : \mathrm{Fin}\, n$ in the $(n, m)$ MPC equation:
convective divergence, pressure gradient, and viscous Laplacian. -/
def mpcVelTerm (M : MPCHierarchy) (nu : ℝ) (n m : ℕ) (i : Fin n → Fin 3)
    (t : ℝ) (xv : Fin n → Vec3) (xt : Fin m → Vec3) (a : Fin n) : ℝ :=
  (∑ k : Fin 3,
    coordDeriv
      (fun z ↦ M.H (n + 1) m (Fin.snoc i k) t (Fin.snoc (Function.update xv a z) z) xt)
      k (xv a)) +
  coordDeriv (fun z ↦ M.I n m a i t (Function.update xv a z) xt) (i a) (xv a) -
  nu * Δ (fun z ↦ M.H n m i t (Function.update xv a z) xt) (xv a)

@[simp, grind =]
lemma mpcVelTerm_apply (M : MPCHierarchy) (nu : ℝ) (n m : ℕ) (i : Fin n → Fin 3)
    (t : ℝ) (xv : Fin n → Vec3) (xt : Fin m → Vec3) (a : Fin n) :
    mpcVelTerm M nu n m i t xv xt a =
      (∑ k : Fin 3,
        coordDeriv
          (fun z ↦ M.H (n + 1) m (Fin.snoc i k) t (Fin.snoc (Function.update xv a z) z) xt)
          k (xv a)) +
      coordDeriv (fun z ↦ M.I n m a i t (Function.update xv a z) xt) (i a) (xv a) -
      nu * Δ (fun z ↦ M.H n m i t (Function.update xv a z) xt) (xv a) := by rfl

/-- Single temperature-slot evolution summand at $b : \mathrm{Fin}\, m$ in the $(n, m)$ MPC
equation: convective divergence and thermal diffusivity Laplacian. -/
def mpcTempTerm (M : MPCHierarchy) (alpha : ℝ) (n m : ℕ) (i : Fin n → Fin 3)
    (t : ℝ) (xv : Fin n → Vec3) (xt : Fin m → Vec3) (b : Fin m) : ℝ :=
  (∑ k : Fin 3,
    coordDeriv
      (fun z ↦ M.H (n + 1) m (Fin.snoc i k) t (Fin.snoc xv z) (Function.update xt b z))
      k (xt b)) -
  alpha * Δ (fun z ↦ M.H n m i t xv (Function.update xt b z)) (xt b)

@[simp, grind =]
lemma mpcTempTerm_apply (M : MPCHierarchy) (alpha : ℝ) (n m : ℕ) (i : Fin n → Fin 3)
    (t : ℝ) (xv : Fin n → Vec3) (xt : Fin m → Vec3) (b : Fin m) :
    mpcTempTerm M alpha n m i t xv xt b =
      (∑ k : Fin 3,
        coordDeriv
          (fun z ↦ M.H (n + 1) m (Fin.snoc i k) t (Fin.snoc xv z) (Function.update xt b z))
          k (xt b)) -
      alpha * Δ (fun z ↦ M.H n m i t xv (Function.update xt b z)) (xt b) := by rfl

/-- Pointwise evaluation of the $(n, m)$-order mixed velocity–temperature MPC PDE at
`(i, t, xv, xt)`. -/
def SatisfiesMPCEq (M : MPCHierarchy) (nu alpha : ℝ) (TSet : Set ℝ) (XSet : Set Vec3) : Prop :=
  ∀ (n m : ℕ) (i : Fin n → Fin 3),
    ∀ t ∈ TSet, ∀ xv : Fin n → Vec3, (∀ c, xv c ∈ XSet) →
      ∀ xt : Fin m → Vec3, (∀ d, xt d ∈ XSet) →
        deriv (fun s ↦ M.H n m i s xv xt) t +
          (∑ a : Fin n, mpcVelTerm M nu n m i t xv xt a) +
          (∑ b : Fin m, mpcTempTerm M alpha n m i t xv xt b) = 0

lemma satisfiesMPCEq_def (M : MPCHierarchy) (nu alpha : ℝ) (TSet : Set ℝ) (XSet : Set Vec3) :
    SatisfiesMPCEq M nu alpha TSet XSet =
      (∀ (n m : ℕ) (i : Fin n → Fin 3),
        ∀ t ∈ TSet, ∀ xv : Fin n → Vec3, (∀ c, xv c ∈ XSet) →
          ∀ xt : Fin m → Vec3, (∀ d, xt d ∈ XSet) →
            deriv (fun s ↦ M.H n m i s xv xt) t +
              (∑ a : Fin n, mpcVelTerm M nu n m i t xv xt a) +
              (∑ b : Fin m, mpcTempTerm M alpha n m i t xv xt b) = 0) := by rfl

@[grind =]
lemma satisfiesMPCEq_iff {M : MPCHierarchy} {nu alpha : ℝ}
    {TSet : Set ℝ} {XSet : Set Vec3} :
    SatisfiesMPCEq M nu alpha TSet XSet ↔
      ∀ (n m : ℕ) (i : Fin n → Fin 3),
        ∀ t ∈ TSet, ∀ xv : Fin n → Vec3, (∀ c, xv c ∈ XSet) →
          ∀ xt : Fin m → Vec3, (∀ d, xt d ∈ XSet) →
            deriv (fun s ↦ M.H n m i s xv xt) t +
              (∑ a : Fin n, mpcVelTerm M nu n m i t xv xt a) +
              (∑ b : Fin m, mpcTempTerm M alpha n m i t xv xt b) = 0 := by exact Iff.rfl

/-- Nondimensional form of the MPC equation with parameters `1 / Re_tau` and `1 / Pe_tau`. -/
def SatisfiesNondimMPCEq (M : MPCHierarchy) (reTau peTau : ℝ)
    (TSet : Set ℝ) (XSet : Set Vec3) : Prop :=
  SatisfiesMPCEq M reTau⁻¹ peTau⁻¹ TSet XSet

lemma satisfiesNondimMPCEq_def (M : MPCHierarchy) (reTau peTau : ℝ)
    (TSet : Set ℝ) (XSet : Set Vec3) :
    SatisfiesNondimMPCEq M reTau peTau TSet XSet =
      SatisfiesMPCEq M reTau⁻¹ peTau⁻¹ TSet XSet := by rfl

@[simp, grind =]
lemma satisfiesNondimMPCEq_iff {M : MPCHierarchy} {reTau peTau : ℝ}
    {TSet : Set ℝ} {XSet : Set Vec3} :
    SatisfiesNondimMPCEq M reTau peTau TSet XSet ↔
      SatisfiesMPCEq M reTau⁻¹ peTau⁻¹ TSet XSet := by exact Iff.rfl

/-- First MPC continuity equation: divergence of `H_{i_{\{n\}}\Theta_{\{m\}}}` with respect to
velocity slot `l : Fin n` vanishes identically. -/
def SatisfiesMPCCont1 (M : MPCHierarchy) (TSet : Set ℝ) (XSet : Set Vec3) : Prop :=
  ∀ (n m : ℕ) (i : Fin n → Fin 3) (l : Fin n),
    ∀ t ∈ TSet, ∀ xv : Fin n → Vec3, (∀ c, xv c ∈ XSet) →
      ∀ xt : Fin m → Vec3, (∀ d, xt d ∈ XSet) →
        ∑ k : Fin 3,
          coordDeriv (fun z ↦ M.H n m (Function.update i l k) t (Function.update xv l z) xt)
            k (xv l) = 0

lemma satisfiesMPCCont1_def (M : MPCHierarchy) (TSet : Set ℝ) (XSet : Set Vec3) :
    SatisfiesMPCCont1 M TSet XSet =
      (∀ (n m : ℕ) (i : Fin n → Fin 3) (l : Fin n),
        ∀ t ∈ TSet, ∀ xv : Fin n → Vec3, (∀ c, xv c ∈ XSet) →
          ∀ xt : Fin m → Vec3, (∀ d, xt d ∈ XSet) →
            ∑ k : Fin 3,
              coordDeriv (fun z ↦ M.H n m (Function.update i l k) t (Function.update xv l z) xt)
                k (xv l) = 0) := by rfl

@[grind =]
lemma satisfiesMPCCont1_iff {M : MPCHierarchy} {TSet : Set ℝ} {XSet : Set Vec3} :
    SatisfiesMPCCont1 M TSet XSet ↔
      ∀ (n m : ℕ) (i : Fin n → Fin 3) (l : Fin n),
        ∀ t ∈ TSet, ∀ xv : Fin n → Vec3, (∀ c, xv c ∈ XSet) →
          ∀ xt : Fin m → Vec3, (∀ d, xt d ∈ XSet) →
            ∑ k : Fin 3,
              coordDeriv (fun z ↦ M.H n m (Function.update i l k) t (Function.update xv l z) xt)
                k (xv l) = 0 := by exact Iff.rfl

/-- Second MPC continuity equation: divergence of `I_{i_{\{n-1\}}\Theta_{\{m\}}[a]_P}` with
respect to velocity slot `l ≠ a` vanishes when `2 ≤ n`. -/
def SatisfiesMPCCont2 (M : MPCHierarchy) (TSet : Set ℝ) (XSet : Set Vec3) : Prop :=
  ∀ (n m : ℕ) (_ : 2 ≤ n) (i : Fin n → Fin 3) (a l : Fin n) (_ : a ≠ l),
    ∀ t ∈ TSet, ∀ xv : Fin n → Vec3, (∀ c, xv c ∈ XSet) →
      ∀ xt : Fin m → Vec3, (∀ d, xt d ∈ XSet) →
        ∑ k : Fin 3,
          coordDeriv
            (fun z ↦ M.I n m a (Function.update i l k) t (Function.update xv l z) xt)
            k (xv l) = 0

lemma satisfiesMPCCont2_def (M : MPCHierarchy) (TSet : Set ℝ) (XSet : Set Vec3) :
    SatisfiesMPCCont2 M TSet XSet =
      (∀ (n m : ℕ) (_ : 2 ≤ n) (i : Fin n → Fin 3) (a l : Fin n) (_ : a ≠ l),
        ∀ t ∈ TSet, ∀ xv : Fin n → Vec3, (∀ c, xv c ∈ XSet) →
          ∀ xt : Fin m → Vec3, (∀ d, xt d ∈ XSet) →
            ∑ k : Fin 3,
              coordDeriv
                (fun z ↦ M.I n m a (Function.update i l k) t (Function.update xv l z) xt)
                k (xv l) = 0) := by rfl

@[grind =]
lemma satisfiesMPCCont2_iff {M : MPCHierarchy} {TSet : Set ℝ} {XSet : Set Vec3} :
    SatisfiesMPCCont2 M TSet XSet ↔
      ∀ (n m : ℕ) (_ : 2 ≤ n) (i : Fin n → Fin 3) (a l : Fin n) (_ : a ≠ l),
        ∀ t ∈ TSet, ∀ xv : Fin n → Vec3, (∀ c, xv c ∈ XSet) →
          ∀ xt : Fin m → Vec3, (∀ d, xt d ∈ XSet) →
            ∑ k : Fin 3,
              coordDeriv
                (fun z ↦ M.I n m a (Function.update i l k) t (Function.update xv l z) xt)
                k (xv l) = 0 := by exact Iff.rfl

/-- Complete MPC hierarchy solution: satisfies the MPC PDE together with both continuity
equations on `TSet × XSet`. -/
def IsMPCSolution (M : MPCHierarchy) (nu alpha : ℝ) (TSet : Set ℝ) (XSet : Set Vec3) : Prop :=
  SatisfiesMPCEq M nu alpha TSet XSet ∧
  SatisfiesMPCCont1 M TSet XSet ∧
  SatisfiesMPCCont2 M TSet XSet

lemma isMPCSolution_def (M : MPCHierarchy) (nu alpha : ℝ) (TSet : Set ℝ) (XSet : Set Vec3) :
    IsMPCSolution M nu alpha TSet XSet =
      (SatisfiesMPCEq M nu alpha TSet XSet ∧
       SatisfiesMPCCont1 M TSet XSet ∧
       SatisfiesMPCCont2 M TSet XSet) := by rfl

@[grind =]
lemma isMPCSolution_iff {M : MPCHierarchy} {nu alpha : ℝ} {TSet : Set ℝ} {XSet : Set Vec3} :
    IsMPCSolution M nu alpha TSet XSet ↔
      SatisfiesMPCEq M nu alpha TSet XSet ∧
      SatisfiesMPCCont1 M TSet XSet ∧
      SatisfiesMPCCont2 M TSet XSet := by exact Iff.rfl

end MPCHierarchy

end Papers.arxiv_2401_16047

end
