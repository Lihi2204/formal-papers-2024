module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Redle, Michael Herty, "An
   Asymptotic-Preserving Scheme for Isentropic Flow in Pipe Networks", arXiv:2411.09162,
   https://arxiv.org/abs/2411.09162v1, DOI: https://doi.org/10.3934/nhm.2025013. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.NumericalAnalysis.FiniteVolume.RiemannSolver
public import PaperLib.NumericalAnalysis.FiniteVolume.SlopeLimiter
public import Papers.arxiv_2411_09162.IsentropicPipeFlow

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# IMEX Time Discretization, Central-Upwind Spatial Scheme, and AP Stability

This module formalizes Sections 3.1–3.4 of Michael Redle and Michael Herty, *An
Asymptotic-Preserving Scheme for Isentropic Flow in Pipe Networks*, *Networks and Heterogeneous
Media* **20**(1) (2025), 254–285 (`arXiv:2411.09162v1`):

1. **Rosenbrock-type IMEX time discretization and semi-discrete elliptic reformulation**
   (`\label{sec3.1}`, `\eqref{eq:IMEXrho}`–`\eqref{eq:elliptic_rho}`):
   implicit friction damping factor `imexPsi`, non-stiff momentum flux `slowMomentumFlux` and
   semi-discrete residual `semiDiscreteSlowResidual`, semi-discrete step predicates
   `IsSemiDiscreteIMEXStep` and `IsSolvedSemiDiscreteIMEX`, exact algebraic equivalence
   `isSemiDiscreteIMEXStep_iff_solved`, and differentiation-substitution derivation of the linear
   elliptic density equation `semiDiscrete_elliptic_density_eq`.
2. **Piecewise-linear generalized minmod reconstruction and Central-Upwind numerical flux**
   (`\label{sec3.2}`, `\eqref{eq:nonstiff}`–`\eqref{eq:wavespeeds}`):
   three-argument `genMinmod3` with exact bridge to `NumericalAnalysis.FiniteVolume.minmod`,
   generalized minmod slope `genMinmodSlopeScalar` / `genMinmodSlope` with reduction to
   `minmodSlope` at $\theta = 1$, affine exactness for $\theta \ge 1$, extremum clipping, range and
   positivity preservation of `reconstructRightMinusScalar` and `reconstructLeftPlusScalar` for
   $\theta \in [0, 2]$, one-sided propagation speeds `cuSpeedPlus` and `cuSpeedMinus`, and
   `centralUpwindFlux` with exact identification as `hllStarFlux` / `hllFlux` plus discrete
   telescoping conservation of `cuCellResidual`.
3. **Fully discrete elliptic density matrix and momentum update** (`\label{sec3.3}`,
   `\eqref{eq:discrete_rho}`–`\eqref{eq:discrete_ru}`):
   interface weights `imexPhi` satisfying $0 < \phi \le 1$, symmetric $N \times N$ tridiagonal
   matrix `ellipticDensityMatrix`, interior and boundary `mulVec` stencil formulas, uniform row
   diagonal-dominance margin `rowDomMargin ≥ 1`, Gershgorin disk exclusion of $0$ and eigenvalue
   lower bound $\lambda \ge 1$, positive definiteness, unique solvability, uniform $\ell_\infty$
   inverse stability `‖A⁻¹ *ᵥ rhs‖ ≤ ‖rhs‖`, and `discreteMomentumUpdate`.
4. **Asymptotic-preserving CFL step and numerical diffusion cancellation** (`\label{sec3.4}`,
   `\eqref{eq:CFL_ap}`–`\eqref{eq:R_ru}`):
   `apCflStep` with uniform $\varepsilon$-independent positive lower bound for
   $\alpha = \varepsilon^b$ ($b \ge 2$) and unbounded step-count advantage over `explicitCflStep`
   as $\varepsilon \to 0^+$, Central-Upwind numerical diffusion `cuDiffusion` with exact flux
   decomposition, cell-residual decomposition into `-centralDiff` plus discrete diffusion
   differences, explicit density-diffusion formula `\eqref{eq:diff_rho}` with $\varepsilon$-uniform
   $\mathcal{O}(1)$ bound, $\mathcal{O}(\varepsilon^{-2})$ momentum-diffusion bound, and exact
   $\varepsilon^2$ cancellation under division by `imexPsi`.

## Main declarations

- Semi-discrete IMEX: `ConservationLaw.PipeNetwork.imexPsi`,
  `ConservationLaw.PipeNetwork.slowMomentumFlux`,
  `ConservationLaw.PipeNetwork.semiDiscreteSlowResidual`,
  `ConservationLaw.PipeNetwork.IsSemiDiscreteIMEXStep`,
  `ConservationLaw.PipeNetwork.IsSolvedSemiDiscreteIMEX`,
  `ConservationLaw.PipeNetwork.isSemiDiscreteIMEXStep_iff_solved`,
  `ConservationLaw.PipeNetwork.semiDiscrete_elliptic_density_eq`.
- Spatial CU scheme: `ConservationLaw.PipeNetwork.genMinmod3`,
  `ConservationLaw.PipeNetwork.genMinmodSlopeScalar`,
  `ConservationLaw.PipeNetwork.genMinmodSlope`,
  `ConservationLaw.PipeNetwork.reconstructRightMinusScalar`,
  `ConservationLaw.PipeNetwork.reconstructLeftPlusScalar`,
  `ConservationLaw.PipeNetwork.reconstructRightMinus`,
  `ConservationLaw.PipeNetwork.reconstructLeftPlus`,
  `ConservationLaw.PipeNetwork.cuSpeedPlus`,
  `ConservationLaw.PipeNetwork.cuSpeedMinus`,
  `ConservationLaw.PipeNetwork.centralUpwindFlux`,
  `ConservationLaw.PipeNetwork.cuCellResidual`.
- Fully discrete elliptic solve: `ConservationLaw.PipeNetwork.imexPhi`,
  `ConservationLaw.PipeNetwork.ellipticDensityMatrix`,
  `ConservationLaw.PipeNetwork.one_le_rowDomMargin_ellipticDensityMatrix`,
  `ConservationLaw.PipeNetwork.isStrictlyRowDiagDominant_ellipticDensityMatrix`,
  `ConservationLaw.PipeNetwork.zero_notMem_gershgorinRowDisk_ellipticDensityMatrix`,
  `ConservationLaw.PipeNetwork.posDef_ellipticDensityMatrix`,
  `ConservationLaw.PipeNetwork.existsUnique_ellipticDensityMatrix_mulVec`,
  `ConservationLaw.PipeNetwork.norm_inv_ellipticDensityMatrix_mulVec_le`,
  `ConservationLaw.PipeNetwork.discreteDensityRhs`,
  `ConservationLaw.PipeNetwork.discreteMomentumUpdate`.
- AP stability & diffusion: `ConservationLaw.PipeNetwork.apCflStep`,
  `ConservationLaw.PipeNetwork.apCflStep_ge_uniform_of_ap`,
  `ConservationLaw.PipeNetwork.tendsto_explicit_to_ap_step_ratio_atTop`,
  `ConservationLaw.PipeNetwork.cuDiffusion`,
  `ConservationLaw.PipeNetwork.centralUpwindFlux_eq_avg_add_cuDiffusion`,
  `ConservationLaw.PipeNetwork.cuCellResidual_eq_neg_centralDiff_sub_diffusion`,
  `ConservationLaw.PipeNetwork.cuDiffusion_slowSplitFlux_zero`,
  `ConservationLaw.PipeNetwork.abs_cuDiffusion_rho_le_uniform`,
  `ConservationLaw.PipeNetwork.abs_cuDiffusion_momentum_le_div_eps_sq`,
  `ConservationLaw.PipeNetwork.abs_dt_mul_div_imexPsi_le_of_div_eps_sq`,
  `ConservationLaw.PipeNetwork.exists_subsonic_ap_discretization_witness`.

## Source correspondence

- `main.tex` (`arXiv:2411.09162v1`):
  `\label{sec2.1}`, `\eqref{eq:IMEXrho}`, `\eqref{eq:IMEXru}`,
  `\eqref{eq:semi_rho}`, `\eqref{eq:semi_ru}`, `\eqref{eq:psi}`, `\eqref{eq:elliptic_rho}`,
  `\eqref{eq:nonstiff}`, `\eqref{eq:CUflux}`, `\eqref{eq:UpmHalf}`, `\eqref{eq:wavespeeds}`,
  `\eqref{eq:discrete_rho}`, `\eqref{eq:discrete_ru}`, `\eqref{eq:CFL_ap}`, `\eqref{eq:diff}`,
  `\eqref{eq:diff_rho}`, `\eqref{eq:R_rho}`, `\eqref{eq:R_ru}`, `\label{sec4}`.

## Formalization Notes

None for the declarations in this module; see `README.md#formalization-notes` for
compiled-source discrepancies in Sections 2.2 and 3.6.
-/

@[expose] public section

noncomputable section

open Filter Set Topology Matrix NumericalAnalysis.FiniteVolume

namespace ConservationLaw.PipeNetwork

/-! ### 1. Rosenbrock-Type IMEX Time Discretization and Semi-Discrete Elliptic Equation -/

section SemiDiscreteIMEX

/-- Implicit friction damping factor
$\Psi^n = 1 + \Delta t \cdot \frac{C_\delta \kappa}{2 \varepsilon^2} |u^n|$. -/
def imexPsi (dt Cδ κ ε u : ℝ) : ℝ :=
  1 + dt * (Cδ * κ / (2 * ε ^ 2)) * |u|

theorem imexPsi_def (dt Cδ κ ε u : ℝ) :
    imexPsi dt Cδ κ ε u = 1 + dt * (Cδ * κ / (2 * ε ^ 2)) * |u| := rfl

@[simp, grind =]
theorem imexPsi_zero_vel (dt Cδ κ ε : ℝ) : imexPsi dt Cδ κ ε 0 = 1 := by
  simp [imexPsi]

@[simp, grind =]
theorem imexPsi_zero_dt (Cδ κ ε u : ℝ) : imexPsi 0 Cδ κ ε u = 1 := by
  simp [imexPsi]

@[simp]
theorem imexPsi_neg_vel (dt Cδ κ ε u : ℝ) : imexPsi dt Cδ κ ε (-u) = imexPsi dt Cδ κ ε u := by
  simp [imexPsi]

/-- For nonnegative $\Delta t, C_\delta, \kappa$, the damping factor satisfies $\Psi \ge 1$. -/
theorem one_le_imexPsi {dt Cδ κ : ℝ} (hdt : 0 ≤ dt) (hC : 0 ≤ Cδ) (hκ : 0 ≤ κ) (ε u : ℝ) :
    1 ≤ imexPsi dt Cδ κ ε u := by
  rw [imexPsi_def]
  have hterm : 0 ≤ dt * (Cδ * κ / (2 * ε ^ 2)) * |u| :=
    mul_nonneg (mul_nonneg hdt (div_nonneg (mul_nonneg hC hκ) (mul_nonneg zero_le_two
      (sq_nonneg ε)))) (abs_nonneg u)
  linarith

/-- Strict positivity $0 < \Psi$ for nonnegative $\Delta t, C_\delta, \kappa$. -/
theorem imexPsi_pos {dt Cδ κ : ℝ} (hdt : 0 ≤ dt) (hC : 0 ≤ Cδ) (hκ : 0 ≤ κ) (ε u : ℝ) :
    0 < imexPsi dt Cδ κ ε u :=
  zero_lt_one.trans_le (one_le_imexPsi hdt hC hκ ε u)

/-- Nonvanishing $\Psi \neq 0$ for nonnegative $\Delta t, C_\delta, \kappa$. -/
theorem imexPsi_ne_zero {dt Cδ κ : ℝ} (hdt : 0 ≤ dt) (hC : 0 ≤ Cδ) (hκ : 0 ≤ κ) (ε u : ℝ) :
    imexPsi dt Cδ κ ε u ≠ 0 :=
  (imexPsi_pos hdt hC hκ ε u).ne'

/-- For strictly positive parameters $\Delta t, C_\delta, \kappa, \varepsilon > 0$, we have
$1 < \Psi \iff u \neq 0$. -/
theorem one_lt_imexPsi_iff {dt Cδ κ ε u : ℝ} (hdt : 0 < dt) (hC : 0 < Cδ) (hκ : 0 < κ)
    (hε : 0 < ε) : 1 < imexPsi dt Cδ κ ε u ↔ u ≠ 0 := by
  rw [imexPsi_def]
  have hcoeff : 0 < dt * (Cδ * κ / (2 * ε ^ 2)) :=
    mul_pos hdt (div_pos (mul_pos hC hκ) (mul_pos two_pos (sq_pos_of_pos hε)))
  constructor
  · intro h hu
    rw [hu, abs_zero, mul_zero, add_zero] at h
    exact lt_irrefl 1 h
  · intro hu
    linarith [mul_pos hcoeff (abs_pos.mpr hu)]

/-- Momentum component $\rho u^2 + (p(\rho) - a \rho) / \varepsilon^2$ of the slow split flux on
primitive variables. -/
def slowMomentumFlux (γ ε a ρ u : ℝ) : ℝ :=
  ρ * u ^ 2 + (isentropicPressure γ ρ - a * ρ) / ε ^ 2

theorem slowMomentumFlux_def (γ ε a ρ u : ℝ) :
    slowMomentumFlux γ ε a ρ u = ρ * u ^ 2 + (isentropicPressure γ ρ - a * ρ) / ε ^ 2 := rfl

/-- When $\rho \neq 0$, `slowMomentumFlux` agrees with component `1` of `slowSplitFlux` on
`pipeState ρ u`. -/
theorem slowSplitFlux_pipeState_one {γ ε α a ρ u : ℝ} (hρ : ρ ≠ 0) :
    slowSplitFlux γ ε α a (pipeState ρ u) 1 = slowMomentumFlux γ ε a ρ u := by
  rw [slowSplitFlux_pipeState hρ]; rfl

/-- Semi-discrete explicit non-stiff residual $\bm{R}^n = -\partial_x \widetilde{\bm{F}}(\bm{U}^n)$
at spatial point $x$. -/
def semiDiscreteSlowResidual (γ ε α a : ℝ) (ρ u : ℝ → ℝ) (x : ℝ) : Fin 2 → ℝ :=
  ![-α * deriv (fun y ↦ ρ y * u y) x,
    -deriv (fun y ↦ slowMomentumFlux γ ε a (ρ y) (u y)) x]

theorem semiDiscreteSlowResidual_def (γ ε α a : ℝ) (ρ u : ℝ → ℝ) (x : ℝ) :
    semiDiscreteSlowResidual γ ε α a ρ u x =
      ![-α * deriv (fun y ↦ ρ y * u y) x,
        -deriv (fun y ↦ slowMomentumFlux γ ε a (ρ y) (u y)) x] := rfl

@[simp, grind =]
theorem semiDiscreteSlowResidual_zero (γ ε α a : ℝ) (ρ u : ℝ → ℝ) (x : ℝ) :
    semiDiscreteSlowResidual γ ε α a ρ u x 0 = -α * deriv (fun y ↦ ρ y * u y) x := rfl

@[simp, grind =]
theorem semiDiscreteSlowResidual_one (γ ε α a : ℝ) (ρ u : ℝ → ℝ) (x : ℝ) :
    semiDiscreteSlowResidual γ ε α a ρ u x 1 =
      -deriv (fun y ↦ slowMomentumFlux γ ε a (ρ y) (u y)) x := rfl

/-- First-order Rosenbrock-type semi-discrete IMEX step on a spatial domain
$\Omega \subseteq \mathbb{R}$. -/
def IsSemiDiscreteIMEXStep (γ Cδ κ ε dt α a : ℝ) (ρCurr uCurr ρNext qNext : ℝ → ℝ)
    (Ω : Set ℝ) : Prop :=
  ∀ x ∈ Ω,
    DifferentiableAt ℝ (fun y ↦ ρCurr y * uCurr y) x ∧
    DifferentiableAt ℝ qNext x ∧
    DifferentiableAt ℝ (fun y ↦ slowMomentumFlux γ ε a (ρCurr y) (uCurr y)) x ∧
    DifferentiableAt ℝ ρNext x ∧
    (ρNext x - ρCurr x) / dt + α * deriv (fun y ↦ ρCurr y * uCurr y) x +
      (1 - α) * deriv qNext x = 0 ∧
    (qNext x - ρCurr x * uCurr x) / dt +
      deriv (fun y ↦ slowMomentumFlux γ ε a (ρCurr y) (uCurr y)) x +
      (a / ε ^ 2) * deriv ρNext x = -(Cδ * κ / (2 * ε ^ 2)) * |uCurr x| * qNext x

@[simp, grind =]
theorem isSemiDiscreteIMEXStep_iff (γ Cδ κ ε dt α a : ℝ) (ρCurr uCurr ρNext qNext : ℝ → ℝ)
    (Ω : Set ℝ) :
    IsSemiDiscreteIMEXStep γ Cδ κ ε dt α a ρCurr uCurr ρNext qNext Ω ↔
      ∀ x ∈ Ω,
        DifferentiableAt ℝ (fun y ↦ ρCurr y * uCurr y) x ∧
        DifferentiableAt ℝ qNext x ∧
        DifferentiableAt ℝ (fun y ↦ slowMomentumFlux γ ε a (ρCurr y) (uCurr y)) x ∧
        DifferentiableAt ℝ ρNext x ∧
        (ρNext x - ρCurr x) / dt + α * deriv (fun y ↦ ρCurr y * uCurr y) x +
          (1 - α) * deriv qNext x = 0 ∧
        (qNext x - ρCurr x * uCurr x) / dt +
          deriv (fun y ↦ slowMomentumFlux γ ε a (ρCurr y) (uCurr y)) x +
          (a / ε ^ 2) * deriv ρNext x = -(Cδ * κ / (2 * ε ^ 2)) * |uCurr x| * qNext x := Iff.rfl

/-- Solved semi-discrete IMEX system for $(\rho^{n+1}, (\rho u)^{n+1})$ on
$\Omega \subseteq \mathbb{R}$. -/
def IsSolvedSemiDiscreteIMEX (γ Cδ κ ε dt α a : ℝ) (ρCurr uCurr ρNext qNext : ℝ → ℝ)
    (Ω : Set ℝ) : Prop :=
  ∀ x ∈ Ω,
    DifferentiableAt ℝ (fun y ↦ ρCurr y * uCurr y) x ∧
    DifferentiableAt ℝ qNext x ∧
    DifferentiableAt ℝ (fun y ↦ slowMomentumFlux γ ε a (ρCurr y) (uCurr y)) x ∧
    DifferentiableAt ℝ ρNext x ∧
    ρNext x = ρCurr x + dt * semiDiscreteSlowResidual γ ε α a ρCurr uCurr x 0 -
      dt * (1 - α) * deriv qNext x ∧
    qNext x = (1 / imexPsi dt Cδ κ ε (uCurr x)) *
      (ρCurr x * uCurr x + dt * semiDiscreteSlowResidual γ ε α a ρCurr uCurr x 1 -
        (a * dt / ε ^ 2) * deriv ρNext x)

@[simp, grind =]
theorem isSolvedSemiDiscreteIMEX_iff (γ Cδ κ ε dt α a : ℝ) (ρCurr uCurr ρNext qNext : ℝ → ℝ)
    (Ω : Set ℝ) :
    IsSolvedSemiDiscreteIMEX γ Cδ κ ε dt α a ρCurr uCurr ρNext qNext Ω ↔
      ∀ x ∈ Ω,
        DifferentiableAt ℝ (fun y ↦ ρCurr y * uCurr y) x ∧
        DifferentiableAt ℝ qNext x ∧
        DifferentiableAt ℝ (fun y ↦ slowMomentumFlux γ ε a (ρCurr y) (uCurr y)) x ∧
        DifferentiableAt ℝ ρNext x ∧
        ρNext x = ρCurr x + dt * semiDiscreteSlowResidual γ ε α a ρCurr uCurr x 0 -
          dt * (1 - α) * deriv qNext x ∧
        qNext x = (1 / imexPsi dt Cδ κ ε (uCurr x)) *
          (ρCurr x * uCurr x + dt * semiDiscreteSlowResidual γ ε α a ρCurr uCurr x 1 -
            (a * dt / ε ^ 2) * deriv ρNext x) := Iff.rfl

/-- Exact equivalence between `IsSemiDiscreteIMEXStep` and the solved form
`IsSolvedSemiDiscreteIMEX` whenever $\Delta t \neq 0$ and $\Psi^n(x) \neq 0$ on $\Omega$. -/
theorem isSemiDiscreteIMEXStep_iff_solved {γ Cδ κ ε dt α a : ℝ}
    {ρCurr uCurr ρNext qNext : ℝ → ℝ} {Ω : Set ℝ} (hdt : dt ≠ 0)
    (hpsi : ∀ x ∈ Ω, imexPsi dt Cδ κ ε (uCurr x) ≠ 0) :
    IsSemiDiscreteIMEXStep γ Cδ κ ε dt α a ρCurr uCurr ρNext qNext Ω ↔
      IsSolvedSemiDiscreteIMEX γ Cδ κ ε dt α a ρCurr uCurr ρNext qNext Ω := by
  refine forall₂_congr fun x hx ↦ ?_
  have hp := hpsi x hx
  simp only [semiDiscreteSlowResidual_zero, semiDiscreteSlowResidual_one]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨hrho, hmom⟩
    constructor
    · have hm := congrArg (fun z ↦ dt * z) hrho
      have hl : dt * ((ρNext x - ρCurr x) / dt + α * deriv (fun y ↦ ρCurr y * uCurr y) x +
          (1 - α) * deriv qNext x) =
          (ρNext x - ρCurr x) + dt * α * deriv (fun y ↦ ρCurr y * uCurr y) x +
            dt * (1 - α) * deriv qNext x := by field_simp [hdt]
      rw [hl, mul_zero] at hm; linarith
    · have hm := congrArg (fun z ↦ dt * z) hmom
      have hl : dt * ((qNext x - ρCurr x * uCurr x) / dt +
          deriv (fun y ↦ slowMomentumFlux γ ε a (ρCurr y) (uCurr y)) x +
          a / ε ^ 2 * deriv ρNext x) =
          qNext x - ρCurr x * uCurr x +
            dt * deriv (fun y ↦ slowMomentumFlux γ ε a (ρCurr y) (uCurr y)) x +
            a * dt / ε ^ 2 * deriv ρNext x := by field_simp [hdt]
      rw [hl] at hm
      have hpsi_q : imexPsi dt Cδ κ ε (uCurr x) * qNext x =
          ρCurr x * uCurr x + dt * -deriv (fun y ↦ slowMomentumFlux γ ε a (ρCurr y) (uCurr y)) x -
            a * dt / ε ^ 2 * deriv ρNext x := by
        rw [imexPsi_def]; linarith
      rw [← hpsi_q]; field_simp [hp]
  · rintro ⟨hrho, hmom⟩
    constructor
    · rw [hrho]; field_simp [hdt]; ring
    · have hpsi_q : imexPsi dt Cδ κ ε (uCurr x) * qNext x =
          ρCurr x * uCurr x + dt * -deriv (fun y ↦ slowMomentumFlux γ ε a (ρCurr y) (uCurr y)) x -
            a * dt / ε ^ 2 * deriv ρNext x := by
        rw [hmom]; field_simp [hp]
      rw [imexPsi_def] at hpsi_q
      have hdiv : qNext x - ρCurr x * uCurr x +
          dt * deriv (fun y ↦ slowMomentumFlux γ ε a (ρCurr y) (uCurr y)) x +
          a * dt / ε ^ 2 * deriv ρNext x =
          dt * (-(Cδ * κ / (2 * ε ^ 2)) * |uCurr x| * qNext x) := by linarith
      have hm := congrArg (fun z ↦ z / dt) hdiv
      have hl : (qNext x - ρCurr x * uCurr x +
          dt * deriv (fun y ↦ slowMomentumFlux γ ε a (ρCurr y) (uCurr y)) x +
          a * dt / ε ^ 2 * deriv ρNext x) / dt =
          (qNext x - ρCurr x * uCurr x) / dt +
            deriv (fun y ↦ slowMomentumFlux γ ε a (ρCurr y) (uCurr y)) x +
            a / ε ^ 2 * deriv ρNext x := by field_simp [hdt]
      have hr : dt * (-(Cδ * κ / (2 * ε ^ 2)) * |uCurr x| * qNext x) / dt =
          -(Cδ * κ / (2 * ε ^ 2)) * |uCurr x| * qNext x := mul_div_cancel_left₀ _ hdt
      rwa [hl, hr] at hm

/-- Specialization of `isSemiDiscreteIMEXStep_iff_solved` under physical nonnegativity
$\Delta t > 0$, $C_\delta \ge 0$, $\kappa \ge 0$. -/
theorem isSemiDiscreteIMEXStep_iff_solved_of_pos {γ Cδ κ ε dt α a : ℝ}
    {ρCurr uCurr ρNext qNext : ℝ → ℝ} {Ω : Set ℝ} (hdt : 0 < dt) (hC : 0 ≤ Cδ) (hκ : 0 ≤ κ) :
    IsSemiDiscreteIMEXStep γ Cδ κ ε dt α a ρCurr uCurr ρNext qNext Ω ↔
      IsSolvedSemiDiscreteIMEX γ Cδ κ ε dt α a ρCurr uCurr ρNext qNext Ω :=
  isSemiDiscreteIMEXStep_iff_solved hdt.ne' fun x _ ↦ imexPsi_ne_zero hdt.le hC hκ ε (uCurr x)

/-- Differentiating the solved momentum update in $x$ and substituting into the semi-discrete
mass update on an open domain $\Omega$ yields the linear elliptic density equation for
$\rho^{n+1}$. -/
theorem semiDiscrete_elliptic_density_eq {γ Cδ κ ε dt α a : ℝ}
    {ρCurr uCurr ρNext qNext : ℝ → ℝ} {Ω : Set ℝ} (hΩ : IsOpen Ω)
    (hsol : IsSolvedSemiDiscreteIMEX γ Cδ κ ε dt α a ρCurr uCurr ρNext qNext Ω)
    {x : ℝ} (hx : x ∈ Ω)
    (hd_explicit : DifferentiableAt ℝ
      (fun y ↦ (ρCurr y * uCurr y + dt * semiDiscreteSlowResidual γ ε α a ρCurr uCurr y 1) /
        imexPsi dt Cδ κ ε (uCurr y)) x)
    (hd_diffusive : DifferentiableAt ℝ
      (fun y ↦ deriv ρNext y / imexPsi dt Cδ κ ε (uCurr y)) x) :
    ρNext x - (dt ^ 2 / ε ^ 2) * a * (1 - α) *
        deriv (fun y ↦ deriv ρNext y / imexPsi dt Cδ κ ε (uCurr y)) x =
      ρCurr x + dt * semiDiscreteSlowResidual γ ε α a ρCurr uCurr x 0 -
        dt * (1 - α) * deriv (fun y ↦
          (ρCurr y * uCurr y + dt * semiDiscreteSlowResidual γ ε α a ρCurr uCurr y 1) /
            imexPsi dt Cδ κ ε (uCurr y)) x := by
  have hev : qNext =ᶠ[nhds x] fun y ↦
      (ρCurr y * uCurr y + dt * semiDiscreteSlowResidual γ ε α a ρCurr uCurr y 1) /
        imexPsi dt Cδ κ ε (uCurr y) -
      (a * dt / ε ^ 2) * (deriv ρNext y / imexPsi dt Cδ κ ε (uCurr y)) := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    rw [(hsol y hy).2.2.2.2.2]
    ring
  have hdq : deriv qNext x =
      deriv (fun y ↦ (ρCurr y * uCurr y + dt * semiDiscreteSlowResidual γ ε α a ρCurr uCurr y 1) /
        imexPsi dt Cδ κ ε (uCurr y)) x -
      (a * dt / ε ^ 2) * deriv (fun y ↦ deriv ρNext y / imexPsi dt Cδ κ ε (uCurr y)) x := by
    rw [hev.deriv_eq, deriv_fun_sub hd_explicit (hd_diffusive.const_mul _),
      deriv_const_mul _ hd_diffusive]
  have hrho := (hsol x hx).2.2.2.2.1
  rw [hdq] at hrho
  linear_combination hrho

end SemiDiscreteIMEX

/-! ### 2. Spatial Discretization: Generalized Minmod Reconstruction and Central-Upwind Flux -/

section SpatialCentralUpwind

/-- Symmetric three-argument `minmod` limiter returning zero on mixed signs and the
smallest-magnitude entry on common signs. -/
def genMinmod3 (z₁ z₂ z₃ : ℝ) : ℝ :=
  if 0 < z₁ ∧ 0 < z₂ ∧ 0 < z₃ then min z₁ (min z₂ z₃)
  else if z₁ < 0 ∧ z₂ < 0 ∧ z₃ < 0 then max z₁ (max z₂ z₃)
  else 0

theorem genMinmod3_def (z₁ z₂ z₃ : ℝ) :
    genMinmod3 z₁ z₂ z₃ =
      if 0 < z₁ ∧ 0 < z₂ ∧ 0 < z₃ then min z₁ (min z₂ z₃)
      else if z₁ < 0 ∧ z₂ < 0 ∧ z₃ < 0 then max z₁ (max z₂ z₃)
      else 0 := rfl

/-- Exact associative bridge to `NumericalAnalysis.FiniteVolume.minmod`. -/
theorem genMinmod3_eq_minmod (z₁ z₂ z₃ : ℝ) :
    genMinmod3 z₁ z₂ z₃ = minmod z₁ (minmod z₂ z₃) := by
  by_cases hp : 0 < z₁ ∧ 0 < z₂ ∧ 0 < z₃
  · have h23 : 0 < min z₂ z₃ := lt_min hp.2.1 hp.2.2
    simp [genMinmod3_def, minmod_def, hp, h23]
  · by_cases hn : z₁ < 0 ∧ z₂ < 0 ∧ z₃ < 0
    · have h23 : max z₂ z₃ < 0 := max_lt hn.2.1 hn.2.2
      simp [genMinmod3_def, minmod_def, hn, not_lt.mpr hn.2.1.le,
        not_lt.mpr hn.1.le, h23]
    · have hl : genMinmod3 z₁ z₂ z₃ = 0 := by simp [genMinmod3_def, hp, hn]
      rw [hl]
      by_cases hp23 : 0 < z₂ ∧ 0 < z₃
      · have hz₁ : ¬ 0 < z₁ := fun h ↦ hp ⟨h, hp23⟩
        have hmin_pos : 0 < min z₂ z₃ := lt_min hp23.1 hp23.2
        have h23_eq : minmod z₂ z₃ = min z₂ z₃ := by simp [minmod_def, hp23]
        rw [h23_eq, minmod_def]
        simp [hz₁, not_lt.mpr hmin_pos.le]
      · by_cases hn23 : z₂ < 0 ∧ z₃ < 0
        · have hz₁ : ¬ z₁ < 0 := fun h ↦ hn ⟨h, hn23⟩
          have hmax_neg : max z₂ z₃ < 0 := max_lt hn23.1 hn23.2
          have h23_eq : minmod z₂ z₃ = max z₂ z₃ := by simp [minmod_def, hp23, hn23]
          rw [h23_eq, minmod_def]
          simp [hz₁, not_lt.mpr hmax_neg.le]
        · have h23_eq : minmod z₂ z₃ = 0 := by simp [minmod_def, hp23, hn23]
          rw [h23_eq, minmod_zero_right]

@[simp, grind =]
theorem genMinmod3_self (z : ℝ) : genMinmod3 z z z = z := by
  rw [genMinmod3_eq_minmod, minmod_self, minmod_self]

/-- Oddness of `genMinmod3`. -/
theorem genMinmod3_neg (z₁ z₂ z₃ : ℝ) :
    genMinmod3 (-z₁) (-z₂) (-z₃) = -genMinmod3 z₁ z₂ z₃ := by
  rw [genMinmod3_eq_minmod, genMinmod3_eq_minmod, minmod_neg, minmod_neg]

/-- Reversal symmetry `genMinmod3 z₁ z₂ z₃ = genMinmod3 z₃ z₂ z₁`. -/
theorem genMinmod3_comm_outer (z₁ z₂ z₃ : ℝ) :
    genMinmod3 z₁ z₂ z₃ = genMinmod3 z₃ z₂ z₁ := by
  rw [genMinmod3_def, genMinmod3_def]
  split_ifs with h1 h2 h3 h4 <;>
    first | (simp [min_comm, min_left_comm, max_comm, max_left_comm]; done) | (exfalso; tauto)

/-- Magnitude contraction bound `|genMinmod3 z₁ z₂ z₃| ≤ min |z₁| (min |z₂| |z₃|)`. -/
theorem abs_genMinmod3_le (z₁ z₂ z₃ : ℝ) :
    |genMinmod3 z₁ z₂ z₃| ≤ min |z₁| (min |z₂| |z₃|) := by
  rw [genMinmod3_eq_minmod]
  exact le_min (abs_minmod_le_left z₁ _)
    ((abs_minmod_le_right z₁ _).trans (abs_minmod_le_min z₂ z₃))

/-- Nonnegativity preservation of `genMinmod3`. -/
theorem genMinmod3_nonneg_of_nonneg {z₁ : ℝ} (hz₁ : 0 ≤ z₁) (z₂ z₃ : ℝ) :
    0 ≤ genMinmod3 z₁ z₂ z₃ := by
  rw [genMinmod3_eq_minmod]; exact minmod_nonneg_of_nonneg hz₁

/-- Nonpositivity preservation of `genMinmod3`. -/
theorem genMinmod3_nonpos_of_nonpos {z₁ : ℝ} (hz₁ : z₁ ≤ 0) (z₂ z₃ : ℝ) :
    genMinmod3 z₁ z₂ z₃ ≤ 0 := by
  rw [genMinmod3_eq_minmod]; exact minmod_nonpos_of_nonpos hz₁

/-- Vanishing of `genMinmod3` when the outer arguments have opposite signs or vanish. -/
theorem genMinmod3_eq_zero_of_outer_mul_nonpos {z₁ z₃ : ℝ} (h : z₁ * z₃ ≤ 0) (z₂ : ℝ) :
    genMinmod3 z₁ z₂ z₃ = 0 := by
  rw [genMinmod3_def]
  split_ifs with hp hn
  · linarith [mul_pos hp.1 hp.2.2]
  · linarith [mul_pos_of_neg_of_neg hn.1 hn.2.2]
  · rfl

/-- Scalar generalized minmod slope limiter:
$\mathrm{minmod}(\theta (u_R - u_C)/\Delta x,\; (u_R - u_L)/(2 \Delta x),\;
\theta (u_C - u_L)/\Delta x)$. -/
def genMinmodSlopeScalar (θ dx uL uC uR : ℝ) : ℝ :=
  genMinmod3 (θ * (uR - uC) / dx) ((uR - uL) / (2 * dx)) (θ * (uC - uL) / dx)

theorem genMinmodSlopeScalar_def (θ dx uL uC uR : ℝ) :
    genMinmodSlopeScalar θ dx uL uC uR =
      genMinmod3 (θ * (uR - uC) / dx) ((uR - uL) / (2 * dx)) (θ * (uC - uL) / dx) := rfl

/-- Componentwise vector generalized minmod slope $(U_x)_j^n$ on `Fin 2 → ℝ`. -/
def genMinmodSlope (θ dx : ℝ) (uL uC uR : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ genMinmodSlopeScalar θ dx (uL i) (uC i) (uR i)

theorem genMinmodSlope_def (θ dx : ℝ) (uL uC uR : Fin 2 → ℝ) :
    genMinmodSlope θ dx uL uC uR =
      fun i ↦ genMinmodSlopeScalar θ dx (uL i) (uC i) (uR i) := rfl

@[simp, grind =]
theorem genMinmodSlope_apply (θ dx : ℝ) (uL uC uR : Fin 2 → ℝ) (i : Fin 2) :
    genMinmodSlope θ dx uL uC uR i = genMinmodSlopeScalar θ dx (uL i) (uC i) (uR i) := rfl

/-- At $\theta = 1$ and $\Delta x > 0$, `genMinmodSlopeScalar` reduces to the two-argument
`NumericalAnalysis.FiniteVolume.minmodSlope` because the central difference is the arithmetic
midpoint of the forward and backward differences. -/
theorem genMinmodSlopeScalar_one_eq_minmodSlope {dx : ℝ} (hdx : 0 < dx) (uL uC uR : ℝ) :
    genMinmodSlopeScalar 1 dx uL uC uR = minmodSlope dx uL uC uR := by
  rw [genMinmodSlopeScalar_def, minmodSlope_def]
  set a := (uR - uC) / dx
  set b := (uC - uL) / dx
  have havg : (uR - uL) / (2 * dx) = (a + b) / 2 := by
    dsimp [a, b]; field_simp [hdx.ne']; ring
  rw [one_mul, one_mul, havg]
  by_cases hp : 0 < a ∧ 0 < b
  · have hm_pos : 0 < (a + b) / 2 := by linarith [hp.1, hp.2]
    have hm_ge : min a b ≤ (a + b) / 2 := by
      linarith [min_le_left a b, min_le_right a b]
    have hl : genMinmod3 a ((a + b) / 2) b = min a (min ((a + b) / 2) b) := by
      simp [genMinmod3_def, hp.1, hp.2, hm_pos]
    have hr : minmod b a = min b a := by simp [minmod_def, hp.1, hp.2]
    rw [hl, hr]
    calc min a (min ((a + b) / 2) b)
      _ = min ((a + b) / 2) (min a b) := by
          rw [← min_assoc, min_comm a ((a + b) / 2), min_assoc]
      _ = min a b := min_eq_right hm_ge
      _ = min b a := min_comm a b
  · by_cases hn : a < 0 ∧ b < 0
    · have hm_neg : (a + b) / 2 < 0 := by linarith [hn.1, hn.2]
      have hm_le : (a + b) / 2 ≤ max a b := by
        linarith [le_max_left a b, le_max_right a b]
      have hl : genMinmod3 a ((a + b) / 2) b = max a (max ((a + b) / 2) b) := by
        simp [genMinmod3_def, not_lt.mpr hn.1.le, hn.1, hn.2, hm_neg]
      have hr : minmod b a = max b a := by
        simp [minmod_def, not_lt.mpr hn.2.le, hn.1, hn.2]
      rw [hl, hr]
      calc max a (max ((a + b) / 2) b)
        _ = max ((a + b) / 2) (max a b) := by
            rw [← max_assoc, max_comm a ((a + b) / 2), max_assoc]
        _ = max a b := max_eq_right hm_le
        _ = max b a := max_comm a b
    · have hl : genMinmod3 a ((a + b) / 2) b = 0 := by
        rw [genMinmod3_def]
        have hp' : ¬ (0 < a ∧ 0 < (a + b) / 2 ∧ 0 < b) := fun h ↦ hp ⟨h.1, h.2.2⟩
        have hn' : ¬ (a < 0 ∧ (a + b) / 2 < 0 ∧ b < 0) := fun h ↦ hn ⟨h.1, h.2.2⟩
        simp only [hp', hn', ↓reduceIte]
      have hr : minmod b a = 0 := by
        rw [minmod_def]
        have hp' : ¬ (0 < b ∧ 0 < a) := fun h ↦ hp ⟨h.2, h.1⟩
        have hn' : ¬ (b < 0 ∧ a < 0) := fun h ↦ hn ⟨h.2, h.1⟩
        simp only [hp', hn', ↓reduceIte]
      rw [hl, hr]

/-- Exactness of `genMinmodSlopeScalar` on affine grid states $(u_0 - s \Delta x, u_0,
u_0 + s \Delta x)$ for $\theta \ge 1$ and $\Delta x > 0$. -/
theorem genMinmodSlopeScalar_affine {θ dx : ℝ} (hθ : 1 ≤ θ) (hdx : 0 < dx) (u₀ s : ℝ) :
    genMinmodSlopeScalar θ dx (u₀ - s * dx) u₀ (u₀ + s * dx) = s := by
  rw [genMinmodSlopeScalar_def]
  have h1 : θ * (u₀ + s * dx - u₀) / dx = θ * s := by field_simp [hdx.ne']; ring
  have h2 : (u₀ + s * dx - (u₀ - s * dx)) / (2 * dx) = s := by field_simp [hdx.ne']; ring
  have h3 : θ * (u₀ - (u₀ - s * dx)) / dx = θ * s := by field_simp [hdx.ne']; ring
  rw [h1, h2, h3, genMinmod3_def]
  rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
  · have hθs : θ * s < 0 := mul_neg_of_pos_of_neg (zero_lt_one.trans_le hθ) hs_neg
    have hle : θ * s ≤ s := by nlinarith
    simp [not_lt.mpr hθs.le, hθs, hs_neg, max_eq_left hle, max_eq_right hle]
  · simp
  · have hθs : 0 < θ * s := mul_pos (zero_lt_one.trans_le hθ) hs_pos
    have hge : s ≤ θ * s := by nlinarith
    simp [hθs, hs_pos, min_eq_left hge, min_eq_right hge]

/-- Extremum clipping: at any local extremum $(u_C - u_L)(u_R - u_C) \le 0$,
`genMinmodSlopeScalar` vanishes. -/
theorem genMinmodSlopeScalar_eq_zero_of_extremum (θ dx : ℝ) {uL uC uR : ℝ}
    (hext : (uC - uL) * (uR - uC) ≤ 0) : genMinmodSlopeScalar θ dx uL uC uR = 0 := by
  rw [genMinmodSlopeScalar_def]
  refine genMinmod3_eq_zero_of_outer_mul_nonpos ?_ _
  have hmul : (θ * (uR - uC) / dx) * (θ * (uC - uL) / dx) =
      (θ / dx) ^ 2 * ((uC - uL) * (uR - uC)) := by ring
  rw [hmul]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hext

/-- Left-side scalar cell-interface reconstruction
$U_{j+1/2}^- = \bar{U}_j + \frac{\Delta x}{2} (U_x)_j$. -/
def reconstructRightMinusScalar (θ dx uL uC uR : ℝ) : ℝ :=
  uC + (dx / 2) * genMinmodSlopeScalar θ dx uL uC uR

theorem reconstructRightMinusScalar_def (θ dx uL uC uR : ℝ) :
    reconstructRightMinusScalar θ dx uL uC uR =
      uC + (dx / 2) * genMinmodSlopeScalar θ dx uL uC uR := rfl

/-- Right-side scalar cell-interface reconstruction
$U_{j-1/2}^+ = \bar{U}_j - \frac{\Delta x}{2} (U_x)_j$ (applied on cell $j + 1$ this gives
$U_{j+1/2}^+$). -/
def reconstructLeftPlusScalar (θ dx uL uC uR : ℝ) : ℝ :=
  uC - (dx / 2) * genMinmodSlopeScalar θ dx uL uC uR

theorem reconstructLeftPlusScalar_def (θ dx uL uC uR : ℝ) :
    reconstructLeftPlusScalar θ dx uL uC uR =
      uC - (dx / 2) * genMinmodSlopeScalar θ dx uL uC uR := rfl

/-- Vector left-side interface reconstruction $\bm{U}_{j+1/2}^-$ on `Fin 2 → ℝ`. -/
def reconstructRightMinus (θ dx : ℝ) (uL uC uR : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ reconstructRightMinusScalar θ dx (uL i) (uC i) (uR i)

theorem reconstructRightMinus_def (θ dx : ℝ) (uL uC uR : Fin 2 → ℝ) :
    reconstructRightMinus θ dx uL uC uR =
      fun i ↦ reconstructRightMinusScalar θ dx (uL i) (uC i) (uR i) := rfl

@[simp, grind =]
theorem reconstructRightMinus_apply (θ dx : ℝ) (uL uC uR : Fin 2 → ℝ) (i : Fin 2) :
    reconstructRightMinus θ dx uL uC uR i =
      reconstructRightMinusScalar θ dx (uL i) (uC i) (uR i) := rfl

/-- Vector right-side interface reconstruction $\bm{U}_{j-1/2}^+$ on `Fin 2 → ℝ`. -/
def reconstructLeftPlus (θ dx : ℝ) (uL uC uR : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ reconstructLeftPlusScalar θ dx (uL i) (uC i) (uR i)

theorem reconstructLeftPlus_def (θ dx : ℝ) (uL uC uR : Fin 2 → ℝ) :
    reconstructLeftPlus θ dx uL uC uR =
      fun i ↦ reconstructLeftPlusScalar θ dx (uL i) (uC i) (uR i) := rfl

@[simp, grind =]
theorem reconstructLeftPlus_apply (θ dx : ℝ) (uL uC uR : Fin 2 → ℝ) (i : Fin 2) :
    reconstructLeftPlus θ dx uL uC uR i =
      reconstructLeftPlusScalar θ dx (uL i) (uC i) (uR i) := rfl

/-- Cell-average conservation of the piecewise-linear reconstruction on each cell. -/
theorem reconstructLeftPlusScalar_add_rightMinus_div_two (θ dx uL uC uR : ℝ) :
    (reconstructLeftPlusScalar θ dx uL uC uR + reconstructRightMinusScalar θ dx uL uC uR) / 2 =
      uC := by
  rw [reconstructLeftPlusScalar_def, reconstructRightMinusScalar_def]; ring

/-- Monotone range preservation for `reconstructRightMinusScalar` when $\theta \in [0, 2]$ and
$\Delta x > 0$. -/
theorem reconstructRightMinusScalar_mem_range {θ dx : ℝ} (hθ : θ ∈ Icc 0 2) (hdx : 0 < dx)
    (uL uC uR : ℝ) :
    min uL (min uC uR) ≤ reconstructRightMinusScalar θ dx uL uC uR ∧
      reconstructRightMinusScalar θ dx uL uC uR ≤ max uL (max uC uR) := by
  rw [reconstructRightMinusScalar_def, genMinmodSlopeScalar_def, genMinmod3_def]
  have hminC : min uL (min uC uR) ≤ uC := (min_le_right _ _).trans (min_le_left _ _)
  have hmaxC : uC ≤ max uL (max uC uR) := (le_max_left _ _).trans (le_max_right _ _)
  have hminR : min uL (min uC uR) ≤ uR := (min_le_right _ _).trans (min_le_right _ _)
  have hmaxR : uR ≤ max uL (max uC uR) := (le_max_right _ _).trans (le_max_right _ _)
  split_ifs with hp hn
  · have hpos : 0 ≤ min (θ * (uR - uC) / dx)
        (min ((uR - uL) / (2 * dx)) (θ * (uC - uL) / dx)) :=
      le_min hp.1.le (le_min hp.2.1.le hp.2.2.le)
    have hle1 : min (θ * (uR - uC) / dx)
        (min ((uR - uL) / (2 * dx)) (θ * (uC - uL) / dx)) ≤ θ * (uR - uC) / dx := min_le_left _ _
    have huR_gt : 0 < uR - uC := by
      have hmul : 0 < θ * (uR - uC) := (div_pos_iff_of_pos_right hdx).mp hp.1
      have hθ_pos : 0 < θ := lt_of_le_of_ne hθ.1 fun h0 ↦ by simp [← h0] at hmul
      exact pos_of_mul_pos_right hmul hθ_pos.le
    have hprod_le : (dx / 2) * min (θ * (uR - uC) / dx)
        (min ((uR - uL) / (2 * dx)) (θ * (uC - uL) / dx)) ≤ uR - uC := by
      calc (dx / 2) * min (θ * (uR - uC) / dx)
            (min ((uR - uL) / (2 * dx)) (θ * (uC - uL) / dx))
        _ ≤ (dx / 2) * (θ * (uR - uC) / dx) :=
            mul_le_mul_of_nonneg_left hle1 (by positivity)
        _ = (θ / 2) * (uR - uC) := by field_simp [hdx.ne']
        _ ≤ 1 * (uR - uC) := mul_le_mul_of_nonneg_right (by linarith [hθ.2]) huR_gt.le
        _ = uR - uC := one_mul _
    exact ⟨by linarith [mul_nonneg (half_pos hdx).le hpos], by linarith⟩
  · have hneg : max (θ * (uR - uC) / dx)
        (max ((uR - uL) / (2 * dx)) (θ * (uC - uL) / dx)) ≤ 0 :=
      max_le hn.1.le (max_le hn.2.1.le hn.2.2.le)
    have hge1 : θ * (uR - uC) / dx ≤ max (θ * (uR - uC) / dx)
        (max ((uR - uL) / (2 * dx)) (θ * (uC - uL) / dx)) := le_max_left _ _
    have huR_lt : uR - uC < 0 := by
      have hmul : θ * (uR - uC) < 0 := by
        by_contra hge
        have : 0 ≤ θ * (uR - uC) / dx := div_nonneg (not_lt.mp hge) hdx.le
        linarith [hn.1]
      have hθ_pos : 0 < θ := lt_of_le_of_ne hθ.1 fun h0 ↦ by simp [← h0] at hmul
      exact neg_of_mul_neg_right hmul hθ_pos.le
    have hprod_ge : uR - uC ≤ (dx / 2) * max (θ * (uR - uC) / dx)
        (max ((uR - uL) / (2 * dx)) (θ * (uC - uL) / dx)) := by
      calc uR - uC = 1 * (uR - uC) := (one_mul _).symm
        _ ≤ (θ / 2) * (uR - uC) :=
            mul_le_mul_of_nonpos_right (by linarith [hθ.2]) huR_lt.le
        _ = (dx / 2) * (θ * (uR - uC) / dx) := by field_simp [hdx.ne']
        _ ≤ (dx / 2) * max (θ * (uR - uC) / dx)
              (max ((uR - uL) / (2 * dx)) (θ * (uC - uL) / dx)) :=
            mul_le_mul_of_nonneg_left hge1 (by positivity)
    exact ⟨by linarith, by linarith [mul_nonpos_of_nonneg_of_nonpos (half_pos hdx).le hneg]⟩
  · simp [hminC, hmaxC]

/-- Monotone range preservation for `reconstructLeftPlusScalar` when $\theta \in [0, 2]$ and
$\Delta x > 0$. -/
theorem reconstructLeftPlusScalar_mem_range {θ dx : ℝ} (hθ : θ ∈ Icc 0 2) (hdx : 0 < dx)
    (uL uC uR : ℝ) :
    min uL (min uC uR) ≤ reconstructLeftPlusScalar θ dx uL uC uR ∧
      reconstructLeftPlusScalar θ dx uL uC uR ≤ max uL (max uC uR) := by
  have hsymm : reconstructLeftPlusScalar θ dx uL uC uR =
      reconstructRightMinusScalar θ dx uR uC uL := by
    rw [reconstructLeftPlusScalar_def, reconstructRightMinusScalar_def,
      genMinmodSlopeScalar_def, genMinmodSlopeScalar_def]
    have h1 : θ * (uL - uC) / dx = -(θ * (uC - uL) / dx) := by ring
    have h2 : (uL - uR) / (2 * dx) = -((uR - uL) / (2 * dx)) := by ring
    have h3 : θ * (uC - uR) / dx = -(θ * (uR - uC) / dx) := by ring
    rw [h1, h2, h3, genMinmod3_neg, genMinmod3_comm_outer]; ring
  rw [hsymm]
  obtain ⟨hlo, hhi⟩ := reconstructRightMinusScalar_mem_range hθ hdx uR uC uL
  have hmin_eq : min uL (min uC uR) = min uR (min uC uL) := by
    simp [min_comm, min_left_comm]
  have hmax_eq : max uL (max uC uR) = max uR (max uC uL) := by
    simp [max_comm, max_left_comm]
  exact ⟨hmin_eq.trans_le hlo, hhi.trans_eq hmax_eq.symm⟩

/-- Strict positivity preservation of both reconstructed cell-interface values when cell averages
are positive and $\theta \in [0, 2]$, $\Delta x > 0$. -/
theorem reconstructScalar_pos {θ dx uL uC uR : ℝ} (hθ : θ ∈ Icc 0 2) (hdx : 0 < dx)
    (huL : 0 < uL) (huC : 0 < uC) (huR : 0 < uR) :
    0 < reconstructLeftPlusScalar θ dx uL uC uR ∧
      0 < reconstructRightMinusScalar θ dx uL uC uR := by
  have hmin : 0 < min uL (min uC uR) := lt_min huL (lt_min huC huR)
  exact ⟨hmin.trans_le (reconstructLeftPlusScalar_mem_range hθ hdx uL uC uR).1,
    hmin.trans_le (reconstructRightMinusScalar_mem_range hθ hdx uL uC uR).1⟩

/-- Right-going one-sided Central-Upwind propagation speed $s_{j+1/2}^+ \ge 0$. -/
def cuSpeedPlus (ε α a pDerivMinus uMinus pDerivPlus uPlus : ℝ) : ℝ :=
  max (max (slowEigenvaluePlus ε α a pDerivMinus uMinus)
    (slowEigenvaluePlus ε α a pDerivPlus uPlus)) 0

theorem cuSpeedPlus_def (ε α a pDerivMinus uMinus pDerivPlus uPlus : ℝ) :
    cuSpeedPlus ε α a pDerivMinus uMinus pDerivPlus uPlus =
      max (max (slowEigenvaluePlus ε α a pDerivMinus uMinus)
        (slowEigenvaluePlus ε α a pDerivPlus uPlus)) 0 := rfl

/-- Left-going one-sided Central-Upwind propagation speed $s_{j+1/2}^- \le 0$. -/
def cuSpeedMinus (ε α a pDerivMinus uMinus pDerivPlus uPlus : ℝ) : ℝ :=
  min (min (slowEigenvalueMinus ε α a pDerivMinus uMinus)
    (slowEigenvalueMinus ε α a pDerivPlus uPlus)) 0

theorem cuSpeedMinus_def (ε α a pDerivMinus uMinus pDerivPlus uPlus : ℝ) :
    cuSpeedMinus ε α a pDerivMinus uMinus pDerivPlus uPlus =
      min (min (slowEigenvalueMinus ε α a pDerivMinus uMinus)
        (slowEigenvalueMinus ε α a pDerivPlus uPlus)) 0 := rfl

/-- Nonnegativity $0 \le s_{j+1/2}^+$. -/
theorem cuSpeedPlus_nonneg (ε α a pDerivMinus uMinus pDerivPlus uPlus : ℝ) :
    0 ≤ cuSpeedPlus ε α a pDerivMinus uMinus pDerivPlus uPlus := le_max_right _ _

/-- Nonpositivity $s_{j+1/2}^- \le 0$. -/
theorem cuSpeedMinus_nonpos (ε α a pDerivMinus uMinus pDerivPlus uPlus : ℝ) :
    cuSpeedMinus ε α a pDerivMinus uMinus pDerivPlus uPlus ≤ 0 := min_le_right _ _

/-- Ordering $s_{j+1/2}^- \le s_{j+1/2}^+$. -/
theorem cuSpeedMinus_le_cuSpeedPlus (ε α a pDerivMinus uMinus pDerivPlus uPlus : ℝ) :
    cuSpeedMinus ε α a pDerivMinus uMinus pDerivPlus uPlus ≤
      cuSpeedPlus ε α a pDerivMinus uMinus pDerivPlus uPlus :=
  (cuSpeedMinus_nonpos _ _ _ _ _ _ _).trans (cuSpeedPlus_nonneg _ _ _ _ _ _ _)

/-- Strict separation $s_{j+1/2}^- < s_{j+1/2}^+$ whenever `slowWaveDiscriminant` is positive on
the left reconstructed state. -/
theorem cuSpeedMinus_lt_cuSpeedPlus_of_discriminant_pos
    {ε α a pDerivMinus uMinus pDerivPlus uPlus : ℝ}
    (hΔ : 0 < slowWaveDiscriminant ε α a pDerivMinus uMinus) :
    cuSpeedMinus ε α a pDerivMinus uMinus pDerivPlus uPlus <
      cuSpeedPlus ε α a pDerivMinus uMinus pDerivPlus uPlus := by
  have hrt : 0 < Real.sqrt (slowWaveDiscriminant ε α a pDerivMinus uMinus) :=
    Real.sqrt_pos.mpr hΔ
  have hlo : cuSpeedMinus ε α a pDerivMinus uMinus pDerivPlus uPlus ≤
      uMinus - Real.sqrt (slowWaveDiscriminant ε α a pDerivMinus uMinus) := by
    rw [cuSpeedMinus_def, slowEigenvalueMinus_def]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hhi : uMinus + Real.sqrt (slowWaveDiscriminant ε α a pDerivMinus uMinus) ≤
      cuSpeedPlus ε α a pDerivMinus uMinus pDerivPlus uPlus := by
    rw [cuSpeedPlus_def, slowEigenvaluePlus_def]
    exact (le_max_left _ _).trans (le_max_left _ _)
  linarith

/-- Kurganov–Noelle–Petrova Central-Upwind numerical flux:
$\frac{s^+ \widetilde{F}(U^-) - s^- \widetilde{F}(U^+)}{s^+ - s^-} +
\frac{s^+ s^-}{s^+ - s^-} (U^+ - U^-)$. -/
def centralUpwindFlux (sPlus sMinus : ℝ) (uMinus uPlus fMinus fPlus : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (sPlus - sMinus)⁻¹ • (sPlus • fMinus - sMinus • fPlus) +
    ((sPlus * sMinus) / (sPlus - sMinus)) • (uPlus - uMinus)

theorem centralUpwindFlux_def (sPlus sMinus : ℝ) (uMinus uPlus fMinus fPlus : Fin 2 → ℝ) :
    centralUpwindFlux sPlus sMinus uMinus uPlus fMinus fPlus =
      (sPlus - sMinus)⁻¹ • (sPlus • fMinus - sMinus • fPlus) +
        ((sPlus * sMinus) / (sPlus - sMinus)) • (uPlus - uMinus) := rfl

/-- Exact identification of `centralUpwindFlux` with `NumericalAnalysis.FiniteVolume.hllStarFlux`.
-/
theorem centralUpwindFlux_eq_hllStarFlux (sPlus sMinus : ℝ)
    (uMinus uPlus fMinus fPlus : Fin 2 → ℝ) :
    centralUpwindFlux sPlus sMinus uMinus uPlus fMinus fPlus =
      hllStarFlux sMinus sPlus uMinus uPlus fMinus fPlus := by
  rw [centralUpwindFlux_def, hllStarFlux_def]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- When $s^- \le 0 \le s^+$ and $s^- < s^+$, `centralUpwindFlux` coincides with the full piecewise
`hllFlux` of Harten–Lax–van Leer. -/
theorem centralUpwindFlux_eq_hllFlux {sPlus sMinus : ℝ} (hm : sMinus ≤ 0) (hp : 0 ≤ sPlus)
    (hlt : sMinus < sPlus) (uMinus uPlus fMinus fPlus : Fin 2 → ℝ) :
    centralUpwindFlux sPlus sMinus uMinus uPlus fMinus fPlus =
      hllFlux sMinus sPlus uMinus uPlus fMinus fPlus := by
  rw [centralUpwindFlux_eq_hllStarFlux, hllFlux_def]
  rcases eq_or_lt_of_le hm with rfl | hm_neg
  · have hp_pos : 0 < sPlus := hlt
    simp [hllStarFlux_zero_left hp_pos.ne']
  · rcases eq_or_lt_of_le hp with rfl | hp_pos
    · simp [not_le.mpr hm_neg, hllStarFlux_zero_right hm_neg.ne]
    · simp [not_le.mpr hm_neg, not_le.mpr hp_pos]

/-- Diagonal consistency of `centralUpwindFlux` whenever $s^- \neq s^+$. -/
theorem centralUpwindFlux_self {sPlus sMinus : ℝ} (hne : sMinus ≠ sPlus) (U F : Fin 2 → ℝ) :
    centralUpwindFlux sPlus sMinus U U F F = F := by
  rw [centralUpwindFlux_eq_hllStarFlux]
  exact hllStarFlux_self hne U F

/-- Non-stiff cell residual $\mathcal{R}_j^n = -(\widetilde{\mathcal{F}}_{j+1/2}^n -
\widetilde{\mathcal{F}}_{j-1/2}^n) / \Delta x$. -/
def cuCellResidual (dx : ℝ) (fluxLeft fluxRight : Fin 2 → ℝ) : Fin 2 → ℝ :=
  -(dx⁻¹) • (fluxRight - fluxLeft)

theorem cuCellResidual_def (dx : ℝ) (fluxLeft fluxRight : Fin 2 → ℝ) :
    cuCellResidual dx fluxLeft fluxRight = -(dx⁻¹) • (fluxRight - fluxLeft) := rfl

/-- Exact discrete conservation of `cuCellResidual` across an $N$-cell pipe: the $\Delta x$-weighted
sum of cell residuals equals boundary net inflow $\widetilde{\mathcal{F}}_{1/2} -
\widetilde{\mathcal{F}}_{N+1/2}$. -/
theorem dx_smul_sum_cuCellResidual {N : ℕ} {dx : ℝ} (hdx : dx ≠ 0)
    (flux : Fin (N + 1) → Fin 2 → ℝ) :
    dx • (∑ j : Fin N, cuCellResidual dx (flux j.castSucc) (flux j.succ)) =
      flux 0 - flux (Fin.last N) := by
  have hterm : ∀ j : Fin N,
      dx • cuCellResidual dx (flux j.castSucc) (flux j.succ) =
        -(flux j.succ - flux j.castSucc) := fun j ↦ by
    rw [cuCellResidual_def, smul_smul, mul_neg, mul_inv_cancel₀ hdx, neg_one_smul]
  rw [Finset.smul_sum, Finset.sum_congr rfl (fun j _ ↦ hterm j), Finset.sum_neg_distrib,
    sum_fin_succ_sub_castSucc, neg_sub]

end SpatialCentralUpwind

/-! ### 3. Fully Discrete Elliptic Density Matrix and Momentum Update -/

section FullyDiscreteIMEX

/-- Harmonic-average interface weight $\phi_{j+1/2}^n = \frac{1}{2}\left(\frac{1}{\Psi_j^n} +
\frac{1}{\Psi_{j+1}^n}\right)$. -/
def imexPhi (psiL psiR : ℝ) : ℝ :=
  (1 / 2) * (1 / psiL + 1 / psiR)

theorem imexPhi_def (psiL psiR : ℝ) :
    imexPhi psiL psiR = (1 / 2) * (1 / psiL + 1 / psiR) := rfl

@[simp, grind =]
theorem imexPhi_one_one : imexPhi 1 1 = 1 := by norm_num [imexPhi]

/-- Symmetry `imexPhi psiL psiR = imexPhi psiR psiL`. -/
theorem imexPhi_comm (psiL psiR : ℝ) : imexPhi psiL psiR = imexPhi psiR psiL := by
  rw [imexPhi_def, imexPhi_def]; ring

/-- Bounds $0 < \phi_{j+1/2}^n \le 1$ whenever $\Psi_j^n \ge 1$ and $\Psi_{j+1}^n \ge 1$. -/
theorem imexPhi_pos_and_le_one {psiL psiR : ℝ} (hL : 1 ≤ psiL) (hR : 1 ≤ psiR) :
    0 < imexPhi psiL psiR ∧ imexPhi psiL psiR ≤ 1 := by
  rw [imexPhi_def]
  have hpL : 0 < psiL := zero_lt_one.trans_le hL
  have hpR : 0 < psiR := zero_lt_one.trans_le hR
  have h1L : 1 / psiL ≤ 1 := div_le_one_of_le₀ hL hpL.le
  have h1R : 1 / psiR ≤ 1 := div_le_one_of_le₀ hR hpR.le
  exact ⟨by positivity, by linarith⟩

/-- Symmetric $N \times N$ tridiagonal elliptic matrix representing the left-hand side of the fully
discrete density solve with elliptic parameter
$\mu = \frac{\Delta t^2}{\Delta x^2 \varepsilon^2} a^n (1 - \alpha) \ge 0$ and interface weights
$\phi : \mathrm{Fin}\,(N + 1) \to \mathbb{R}$. -/
def ellipticDensityMatrix (N : ℕ) (μ : ℝ) (φ : Fin (N + 1) → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i k ↦
    if i = k then 1 + μ * (φ i.succ + φ i.castSucc)
    else if k.val + 1 = i.val then -μ * φ i.castSucc
    else if i.val + 1 = k.val then -μ * φ i.succ
    else 0

theorem ellipticDensityMatrix_apply (N : ℕ) (μ : ℝ) (φ : Fin (N + 1) → ℝ) (i k : Fin N) :
    ellipticDensityMatrix N μ φ i k =
      if i = k then 1 + μ * (φ i.succ + φ i.castSucc)
      else if k.val + 1 = i.val then -μ * φ i.castSucc
      else if i.val + 1 = k.val then -μ * φ i.succ
      else 0 := rfl

@[simp, grind =]
theorem ellipticDensityMatrix_diag (N : ℕ) (μ : ℝ) (φ : Fin (N + 1) → ℝ) (i : Fin N) :
    ellipticDensityMatrix N μ φ i i = 1 + μ * (φ i.succ + φ i.castSucc) := by
  simp [ellipticDensityMatrix_apply]

/-- Symmetry of `ellipticDensityMatrix` for all $N$, $\mu$, and $\phi$. -/
theorem isSymm_ellipticDensityMatrix (N : ℕ) (μ : ℝ) (φ : Fin (N + 1) → ℝ) :
    (ellipticDensityMatrix N μ φ).IsSymm := by
  ext i k
  simp only [Matrix.transpose_apply, ellipticDensityMatrix_apply]
  by_cases hik : i = k
  · subst hik; simp
  · have hki : k ≠ i := Ne.symm hik
    simp only [hik, hki, ↓reduceIte]
    by_cases h1 : i.val + 1 = k.val
    · have h2 : ¬ (k.val + 1 = i.val) := by omega
      have hfin : k.castSucc = i.succ := Fin.ext (by simp [h1])
      simp [h1, h2, hfin]
    · by_cases h2 : k.val + 1 = i.val
      · have hfin : i.castSucc = k.succ := Fin.ext (by simp [h2])
        simp [h1, h2, hfin]
      · simp [h1, h2]

/-- Hermitian property of `ellipticDensityMatrix` over $\mathbb{R}$. -/
theorem isHermitian_ellipticDensityMatrix (N : ℕ) (μ : ℝ) (φ : Fin (N + 1) → ℝ) :
    (ellipticDensityMatrix N μ φ).IsHermitian :=
  Matrix.IsHermitian.ext fun i j ↦ by
    simpa using congrFun (congrFun (isSymm_ellipticDensityMatrix N μ φ) i) j

/-- Exact interior row stencil of `ellipticDensityMatrix *ᵥ ρ` on every interior cell
$0 < j < N - 1$. -/
theorem ellipticDensityMatrix_mulVec_interior {N : ℕ} (μ : ℝ) (φ : Fin (N + 1) → ℝ)
    (ρ : Fin N → ℝ) {j : Fin N} (h0 : 0 < j.val) (hN : j.val + 1 < N) :
    (ellipticDensityMatrix N μ φ *ᵥ ρ) j =
      ρ j - μ * (φ j.succ * ρ ⟨j.val + 1, hN⟩ -
        (φ j.succ + φ j.castSucc) * ρ j +
        φ j.castSucc * ρ ⟨j.val - 1, by omega⟩) := by
  let jPrev : Fin N := ⟨j.val - 1, by omega⟩
  let jNext : Fin N := ⟨j.val + 1, hN⟩
  have hjPrev_ne : jPrev ≠ j := fun h ↦ by have := congrArg Fin.val h; dsimp [jPrev] at this; omega
  have hjNext_ne : jNext ≠ j := fun h ↦ by have := congrArg Fin.val h; dsimp [jNext] at this; omega
  have hjPrev_next : jPrev ≠ jNext := fun h ↦ by
    have := congrArg Fin.val h; dsimp [jPrev, jNext] at this; omega
  simp only [Matrix.mulVec, dotProduct]
  rw [(Finset.add_sum_erase Finset.univ
      (fun k ↦ ellipticDensityMatrix N μ φ j k * ρ k) (Finset.mem_univ j)).symm,
    (Finset.add_sum_erase (Finset.univ.erase j)
      (fun k ↦ ellipticDensityMatrix N μ φ j k * ρ k)
      (Finset.mem_erase.mpr ⟨hjPrev_ne, Finset.mem_univ _⟩)).symm,
    (Finset.add_sum_erase ((Finset.univ.erase j).erase jPrev)
      (fun k ↦ ellipticDensityMatrix N μ φ j k * ρ k)
      (Finset.mem_erase.mpr ⟨hjPrev_next.symm,
        Finset.mem_erase.mpr ⟨hjNext_ne, Finset.mem_univ _⟩⟩)).symm]
  have hzero : ∑ k ∈ (((Finset.univ.erase j).erase jPrev).erase jNext),
      ellipticDensityMatrix N μ φ j k * ρ k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_ne_next : k ≠ jNext := (Finset.mem_erase.mp hk).1
    have hk_ne_prev : k ≠ jPrev := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hk_ne_j : k ≠ j :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2).1
    have h2 : ¬ (k.val + 1 = j.val) := fun h ↦ hk_ne_prev (Fin.ext (by dsimp [jPrev]; omega))
    have h3 : ¬ (j.val + 1 = k.val) := fun h ↦ hk_ne_next (Fin.ext (by dsimp [jNext]; omega))
    simp [ellipticDensityMatrix_apply, hk_ne_j.symm, h2, h3]
  rw [hzero, add_zero, ellipticDensityMatrix_diag]
  have hPrev_val : ellipticDensityMatrix N μ φ j jPrev = -μ * φ j.castSucc := by
    have h2 : jPrev.val + 1 = j.val := by dsimp [jPrev]; omega
    simp [ellipticDensityMatrix_apply, hjPrev_ne.symm, h2]
  have hNext_val : ellipticDensityMatrix N μ φ j jNext = -μ * φ j.succ := by
    have h2 : ¬ (jNext.val + 1 = j.val) := by dsimp [jNext]; omega
    simp [ellipticDensityMatrix_apply, hjNext_ne.symm, h2, show j.val + 1 = jNext.val from rfl]
  rw [hPrev_val, hNext_val]; ring

/-- Upper bound on the off-diagonal $\ell_1$ row sum of `ellipticDensityMatrix` for $\mu \ge 0$ and
$\phi \ge 0$. -/
theorem offDiagRowSum_ellipticDensityMatrix_le {N : ℕ} {μ : ℝ} (hμ : 0 ≤ μ)
    {φ : Fin (N + 1) → ℝ} (hφ : ∀ m, 0 ≤ φ m) (i : Fin N) :
    (ellipticDensityMatrix N μ φ).offDiagRowSum i ≤ μ * (φ i.succ + φ i.castSucc) := by
  rw [Matrix.offDiagRowSum_def]
  let sL := (Finset.univ.erase i).filter fun k : Fin N ↦ k.val + 1 = i.val
  let sR := (Finset.univ.erase i).filter fun k : Fin N ↦ i.val + 1 = k.val
  have hdisj : Disjoint sL sR := Finset.disjoint_filter.mpr fun k _ h1 h2 ↦ by omega
  have hsub : ∑ k ∈ Finset.univ.erase i, ‖ellipticDensityMatrix N μ φ i k‖ =
      ∑ k ∈ sL ∪ sR, ‖ellipticDensityMatrix N μ φ i k‖ := by
    refine (Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)) fun k hk hnot ↦ ?_).symm
    rw [Finset.mem_union, not_or, Finset.mem_filter, Finset.mem_filter] at hnot
    have h1 : ¬ (k.val + 1 = i.val) := fun h ↦ hnot.1 ⟨hk, h⟩
    have h2 : ¬ (i.val + 1 = k.val) := fun h ↦ hnot.2 ⟨hk, h⟩
    simp [ellipticDensityMatrix_apply, (Finset.mem_erase.mp hk).1.symm, h1, h2]
  rw [hsub, Finset.sum_union hdisj]
  have hL_card : sL.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦
    Fin.ext (by linarith [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2])
  have hR_card : sR.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦
    Fin.ext (by linarith [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2])
  have hL_le : ∑ k ∈ sL, ‖ellipticDensityMatrix N μ φ i k‖ ≤ μ * φ i.castSucc := by
    calc ∑ k ∈ sL, ‖ellipticDensityMatrix N μ φ i k‖
      _ ≤ ∑ _k ∈ sL, (μ * φ i.castSucc) := Finset.sum_le_sum fun k hk ↦ by
          simp [ellipticDensityMatrix_apply,
            (Finset.mem_erase.mp (Finset.mem_filter.mp hk).1).1.symm,
            (Finset.mem_filter.mp hk).2, abs_of_nonneg hμ, abs_of_nonneg (hφ _)]
      _ = sL.card * (μ * φ i.castSucc) := by simp
      _ ≤ 1 * (μ * φ i.castSucc) := mul_le_mul_of_nonneg_right
          (by exact_mod_cast hL_card) (mul_nonneg hμ (hφ _))
      _ = μ * φ i.castSucc := one_mul _
  have hR_le : ∑ k ∈ sR, ‖ellipticDensityMatrix N μ φ i k‖ ≤ μ * φ i.succ := by
    calc ∑ k ∈ sR, ‖ellipticDensityMatrix N μ φ i k‖
      _ ≤ ∑ _k ∈ sR, (μ * φ i.succ) := Finset.sum_le_sum fun k hk ↦ by
          have h2 : i.val + 1 = k.val := (Finset.mem_filter.mp hk).2
          simp [ellipticDensityMatrix_apply,
            (Finset.mem_erase.mp (Finset.mem_filter.mp hk).1).1.symm,
            (show ¬ (k.val + 1 = i.val) by omega), h2, abs_of_nonneg hμ, abs_of_nonneg (hφ _)]
      _ = sR.card * (μ * φ i.succ) := by simp
      _ ≤ 1 * (μ * φ i.succ) := mul_le_mul_of_nonneg_right
          (by exact_mod_cast hR_card) (mul_nonneg hμ (hφ _))
      _ = μ * φ i.succ := one_mul _
  linarith

/-- Uniform row diagonal-dominance margin bound `1 ≤ (ellipticDensityMatrix N μ φ).rowDomMargin i`
for all $\mu \ge 0$ and $\phi \ge 0$. -/
theorem one_le_rowDomMargin_ellipticDensityMatrix {N : ℕ} {μ : ℝ} (hμ : 0 ≤ μ)
    {φ : Fin (N + 1) → ℝ} (hφ : ∀ m, 0 ≤ φ m) (i : Fin N) :
    1 ≤ (ellipticDensityMatrix N μ φ).rowDomMargin i := by
  have hdiag : 0 ≤ 1 + μ * (φ i.succ + φ i.castSucc) :=
    add_nonneg zero_le_one (mul_nonneg hμ (add_nonneg (hφ _) (hφ _)))
  rw [Matrix.rowDomMargin_def, ellipticDensityMatrix_diag, Real.norm_eq_abs, abs_of_nonneg hdiag]
  linarith [offDiagRowSum_ellipticDensityMatrix_le hμ hφ i]

/-- Strict row diagonal dominance of `ellipticDensityMatrix` for $\mu \ge 0$ and $\phi \ge 0$. -/
theorem isStrictlyRowDiagDominant_ellipticDensityMatrix {N : ℕ} {μ : ℝ} (hμ : 0 ≤ μ)
    {φ : Fin (N + 1) → ℝ} (hφ : ∀ m, 0 ≤ φ m) :
    (ellipticDensityMatrix N μ φ).IsStrictlyRowDiagDominant :=
  Matrix.isStrictlyRowDiagDominant_of_pos_le_rowDomMargin one_pos
    (one_le_rowDomMargin_ellipticDensityMatrix hμ hφ)

/-- Gershgorin circle theorem exclusion of zero: $0$ lies outside every Gershgorin row disk of
`ellipticDensityMatrix N μ φ`. -/
theorem zero_notMem_gershgorinRowDisk_ellipticDensityMatrix {N : ℕ} {μ : ℝ} (hμ : 0 ≤ μ)
    {φ : Fin (N + 1) → ℝ} (hφ : ∀ m, 0 ≤ φ m) (i : Fin N) :
    (0 : ℝ) ∉ (ellipticDensityMatrix N μ φ).gershgorinRowDisk i := by
  rw [Matrix.mem_gershgorinRowDisk_iff, zero_sub, norm_neg, not_le]
  exact isStrictlyRowDiagDominant_ellipticDensityMatrix hμ hφ i

/-- Every real eigenvalue $\lambda$ of `ellipticDensityMatrix N μ φ` satisfies $\lambda \ge 1$. -/
theorem one_le_eigenvalue_ellipticDensityMatrix {N : ℕ} {μ : ℝ} (hμ : 0 ≤ μ)
    {φ : Fin (N + 1) → ℝ} (hφ : ∀ m, 0 ≤ φ m) {v : Fin N → ℝ} (hv : v ≠ 0) {lam : ℝ}
    (heig : ellipticDensityMatrix N μ φ *ᵥ v = lam • v) : 1 ≤ lam := by
  obtain ⟨i, hi⟩ := Matrix.exists_mem_gershgorinRowDisk_of_mulVec_eq_smul heig hv
  rw [Matrix.mem_gershgorinRowDisk_iff, Real.norm_eq_abs] at hi
  have hdiag_pos : 0 ≤ ellipticDensityMatrix N μ φ i i := by
    rw [ellipticDensityMatrix_diag]
    exact add_nonneg zero_le_one (mul_nonneg hμ (add_nonneg (hφ _) (hφ _)))
  have hmargin := one_le_rowDomMargin_ellipticDensityMatrix hμ hφ i
  rw [Matrix.rowDomMargin_def, Real.norm_eq_abs, abs_of_nonneg hdiag_pos] at hmargin
  linarith [(abs_le.mp hi).1]

/-- Symmetric positive definiteness of `ellipticDensityMatrix N μ φ` for $\mu \ge 0$ and
$\phi \ge 0$. -/
theorem posDef_ellipticDensityMatrix {N : ℕ} {μ : ℝ} (hμ : 0 ≤ μ)
    {φ : Fin (N + 1) → ℝ} (hφ : ∀ m, 0 ≤ φ m) :
    (ellipticDensityMatrix N μ φ).PosDef :=
  (isHermitian_ellipticDensityMatrix N μ φ).posDef_of_isStrictlyRowDiagDominant
    (fun i ↦ by
      simp only [RCLike.re_to_real, ellipticDensityMatrix_diag]
      exact add_nonneg zero_le_one (mul_nonneg hμ (add_nonneg (hφ _) (hφ _))))
    (isStrictlyRowDiagDominant_ellipticDensityMatrix hμ hφ)

/-- Nonvanishing determinant of `ellipticDensityMatrix N μ φ`. -/
theorem det_ellipticDensityMatrix_ne_zero {N : ℕ} {μ : ℝ} (hμ : 0 ≤ μ)
    {φ : Fin (N + 1) → ℝ} (hφ : ∀ m, 0 ≤ φ m) :
    (ellipticDensityMatrix N μ φ).det ≠ 0 :=
  (isStrictlyRowDiagDominant_ellipticDensityMatrix hμ hφ).det_ne_zero

/-- Unit invertibility of `ellipticDensityMatrix N μ φ` in `Matrix (Fin N) (Fin N) ℝ`. -/
theorem isUnit_ellipticDensityMatrix {N : ℕ} {μ : ℝ} (hμ : 0 ≤ μ)
    {φ : Fin (N + 1) → ℝ} (hφ : ∀ m, 0 ≤ φ m) :
    IsUnit (ellipticDensityMatrix N μ φ) :=
  (isStrictlyRowDiagDominant_ellipticDensityMatrix hμ hφ).isUnit

/-- Unique solvability of the fully discrete elliptic density system
`ellipticDensityMatrix N μ φ *ᵥ ρNext = rhs` for every right-hand side `rhs : Fin N → ℝ`. -/
theorem existsUnique_ellipticDensityMatrix_mulVec {N : ℕ} {μ : ℝ} (hμ : 0 ≤ μ)
    {φ : Fin (N + 1) → ℝ} (hφ : ∀ m, 0 ≤ φ m) (rhs : Fin N → ℝ) :
    ∃! ρNext : Fin N → ℝ, ellipticDensityMatrix N μ φ *ᵥ ρNext = rhs :=
  (isStrictlyRowDiagDominant_ellipticDensityMatrix hμ hφ).mulVec_bijective.existsUnique rhs

/-- Uniform $\varepsilon$-, $\Delta t$-, and $\Delta x$-independent $\ell_\infty$ stability bound
`‖(ellipticDensityMatrix N μ φ)⁻¹ *ᵥ rhs‖ ≤ ‖rhs‖`. -/
theorem norm_inv_ellipticDensityMatrix_mulVec_le {N : ℕ} {μ : ℝ} (hμ : 0 ≤ μ)
    {φ : Fin (N + 1) → ℝ} (hφ : ∀ m, 0 ≤ φ m) (rhs : Fin N → ℝ) :
    ‖(ellipticDensityMatrix N μ φ)⁻¹ *ᵥ rhs‖ ≤ ‖rhs‖ := by
  simpa using Matrix.norm_inv_mulVec_le_of_pos_le_rowDomMargin one_pos
    (one_le_rowDomMargin_ellipticDensityMatrix hμ hφ) rhs

/-- Right-hand side of the fully discrete density equation at cell $j$. -/
def discreteDensityRhs (dt dx α : ℝ) (ρCurr qCurr psi : ℤ → ℝ) (res : ℤ → Fin 2 → ℝ) (j : ℤ) :
    ℝ :=
  ρCurr j + dt * (res j 0) -
    dt * (1 - α) * centralDiff dx (fun k ↦ (qCurr k + dt * (res k 1)) / psi k) j

theorem discreteDensityRhs_def (dt dx α : ℝ) (ρCurr qCurr psi : ℤ → ℝ) (res : ℤ → Fin 2 → ℝ)
    (j : ℤ) :
    discreteDensityRhs dt dx α ρCurr qCurr psi res j =
      ρCurr j + dt * (res j 0) -
        dt * (1 - α) * centralDiff dx (fun k ↦ (qCurr k + dt * (res k 1)) / psi k) j := rfl

/-- Fully discrete momentum update at cell $j$:
$(\overline{\rho u})_j^{n+1} = \frac{1}{\Psi_j^n}\left((\overline{\rho u})_j^n +
\Delta t\,\mathcal{R}_j^{\rho u, n} - \frac{a^n \Delta t}{\varepsilon^2} D_x \bar{\rho}_j^{n+1}
\right)$. -/
def discreteMomentumUpdate (dt dx ε a psiJ qCurrJ resMomJ : ℝ) (ρNext : ℤ → ℝ) (j : ℤ) : ℝ :=
  (1 / psiJ) * (qCurrJ + dt * resMomJ - (a * dt / ε ^ 2) * centralDiff dx ρNext j)

theorem discreteMomentumUpdate_def (dt dx ε a psiJ qCurrJ resMomJ : ℝ) (ρNext : ℤ → ℝ) (j : ℤ) :
    discreteMomentumUpdate dt dx ε a psiJ qCurrJ resMomJ ρNext j =
      (1 / psiJ) * (qCurrJ + dt * resMomJ - (a * dt / ε ^ 2) * centralDiff dx ρNext j) := rfl

end FullyDiscreteIMEX

/-! ### 4. Asymptotic-Preserving CFL Condition and Numerical Diffusion Cancellation -/

section StabilityAndDiffusion

/-- Asymptotic-preserving CFL step bound $\Delta t_{\mathrm{AP}} = \nu \Delta x / s_{\max}$. -/
def apCflStep (ν dx sMax : ℝ) : ℝ :=
  cflTimeStep ν dx sMax

theorem apCflStep_def (ν dx sMax : ℝ) : apCflStep ν dx sMax = cflTimeStep ν dx sMax := rfl

/-- `apCflStep` satisfies `SatisfiesCFLCondition` for $0 < \nu \le 1$, $\Delta x > 0$, and
$s_{\max} > 0$. -/
theorem satisfiesCFLCondition_apCflStep {ν dx sMax : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hdx : 0 < dx) (hs : 0 < sMax) :
    SatisfiesCFLCondition (apCflStep ν dx sMax) dx sMax ν :=
  satisfiesCFLCondition_cflTimeStep hν hν1 hdx hs

/-- Pointwise $\varepsilon$-uniform upper bound on the slow-wave speed bound
$|u| + \sqrt{\Delta_{\mathrm{slow}}}$ under $\alpha = \varepsilon^b$
($b \ge 2$, $\varepsilon \in (0, 1]$, $a \le p'(\rho) \le a + d_{\max}$, $|u| \le u_{\max}$). -/
theorem slowCflSpeed_le_uniform_of_ap {γ ε b a ρ u uMax dMax : ℝ} (hε : ε ∈ Ioc 0 1) (hb : 2 ≤ b)
    (ha : a ≤ isentropicPressureDeriv γ ρ) (hu : |u| ≤ uMax)
    (hd : isentropicPressureDeriv γ ρ - a ≤ dMax) :
    |u| + Real.sqrt (slowWaveDiscriminant ε (ε ^ b) a (isentropicPressureDeriv γ ρ) u) ≤
      uMax + Real.sqrt (uMax ^ 2 + dMax) := by
  have hu0 : 0 ≤ uMax := (abs_nonneg u).trans hu
  have husq : u ^ 2 ≤ uMax ^ 2 := by
    rw [← sq_abs u]
    exact pow_le_pow_left₀ (abs_nonneg u) hu 2
  have h1 : (1 - ε ^ b) * u ^ 2 ≤ u ^ 2 := by
    nlinarith [Real.rpow_nonneg hε.1.le b, sq_nonneg u]
  have h2 : ε ^ b * (isentropicPressureDeriv γ ρ - a) / ε ^ 2 ≤
      isentropicPressureDeriv γ ρ - a := by
    rw [mul_div_right_comm, ← Real.rpow_two ε, ← Real.rpow_sub hε.1]
    nlinarith [Real.rpow_le_one hε.1.le hε.2 (sub_nonneg.mpr hb), sub_nonneg.mpr ha]
  have hdisc : slowWaveDiscriminant ε (ε ^ b) a (isentropicPressureDeriv γ ρ) u ≤
      uMax ^ 2 + dMax := by
    rw [slowWaveDiscriminant_def]; linarith
  linarith [Real.sqrt_le_sqrt hdisc]

/-- Uniform $\varepsilon$-independent positive lower bound on `apCflStep` whenever the maximum slow
wave speed $s_{\max}(\varepsilon) > 0$ is bounded above by an $\varepsilon$-independent constant
$S_{\mathrm{unif}}$. -/
theorem apCflStep_ge_uniform_of_ap {ν dx sMax sUnif : ℝ} (hν : 0 < ν) (hdx : 0 < dx)
    (hs : 0 < sMax) (hle : sMax ≤ sUnif) :
    0 < cflTimeStep ν dx sUnif ∧ cflTimeStep ν dx sUnif ≤ apCflStep ν dx sMax := by
  have hsU : 0 < sUnif := hs.trans_le hle
  refine ⟨cflTimeStep_pos hν hdx hsU, ?_⟩
  rw [apCflStep_def, cflTimeStep_def, cflTimeStep_def]
  exact div_le_div_of_nonneg_left (mul_pos hν hdx).le hs hle

/-- Unbounded CFL step-ratio advantage in the low-Mach limit: when $s_{\max}(\varepsilon) > 0$
stays uniformly bounded above by $S_{\mathrm{unif}}$ as $\varepsilon \to 0^+$, the step-size ratio
$\Delta t_{\mathrm{AP}}(\varepsilon) / \Delta t_{\mathrm{ex}}(\varepsilon)$ diverges to $+\infty$.
-/
theorem tendsto_explicit_to_ap_step_ratio_atTop {ν dx uMax cMax sUnif : ℝ} {sMax : ℝ → ℝ}
    (hν : 0 < ν) (hdx : 0 < dx) (hu : 0 ≤ uMax) (hc : 0 < cMax)
    (hs : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), 0 < sMax ε ∧ sMax ε ≤ sUnif) :
    Tendsto (fun ε ↦ apCflStep ν dx (sMax ε) / explicitCflStep ν dx uMax cMax ε)
      (nhdsWithin 0 (Ioi 0)) atTop := by
  by_cases hsU : 0 < sUnif
  · have hpow := Filter.Tendsto.const_mul_atTop (div_pos hc hsU)
      (tendsto_rpow_neg_nhdsGT_zero (by norm_num : (-1 : ℝ) < 0))
    refine Filter.tendsto_atTop_mono' _ ?_ hpow
    filter_upwards [self_mem_nhdsWithin, hs] with ε hε hεs
    have hε_pos : 0 < ε := Set.mem_Ioi.mp hε
    have hnum_pos : 0 < ν * dx := mul_pos hν hdx
    have hden_pos : 0 < uMax + cMax / ε := add_pos_of_nonneg_of_pos hu (div_pos hc hε_pos)
    rw [apCflStep_def, cflTimeStep_def, explicitCflStep_eq_div]
    have hsimp : (ν * dx / sMax ε) / (ν * dx / (uMax + cMax / ε)) =
        (uMax + cMax / ε) / sMax ε := by
      field_simp [hnum_pos.ne', hεs.1.ne', hden_pos.ne']
    rw [hsimp, Real.rpow_neg_one]
    calc cMax / sUnif * ε⁻¹
      _ = (cMax / ε) / sUnif := by ring
      _ ≤ (cMax / ε) / sMax ε :=
          div_le_div_of_nonneg_left (div_pos hc hε_pos).le hεs.1 hεs.2
      _ ≤ (uMax + cMax / ε) / sMax ε :=
          div_le_div_of_nonneg_right (le_add_of_nonneg_left hu) hεs.1.le
  · have hbot : (∅ : Set ℝ) ∈ nhdsWithin (0 : ℝ) (Ioi 0) :=
      Filter.mem_of_superset hs fun ε h ↦ False.elim (hsU (h.1.trans_le h.2))
    rw [Filter.empty_mem_iff_bot.mp hbot]
    exact tendsto_bot

/-- Central-Upwind numerical diffusion vector relative to cell-average fluxes
$\widetilde{\bm{F}}(\bar{\bm{U}}_j^n)$ and $\widetilde{\bm{F}}(\bar{\bm{U}}_{j+1}^n)$. -/
def cuDiffusion (sPlus sMinus : ℝ)
    (uMinus uPlus fMinus fPlus fCellL fCellR : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (sPlus / (2 * (sPlus - sMinus))) • ((2 : ℝ) • fMinus - fCellL - fCellR) -
    (sMinus / (2 * (sPlus - sMinus))) • ((2 : ℝ) • fPlus - fCellL - fCellR) +
    ((sPlus * sMinus) / (sPlus - sMinus)) • (uPlus - uMinus)

theorem cuDiffusion_def (sPlus sMinus : ℝ)
    (uMinus uPlus fMinus fPlus fCellL fCellR : Fin 2 → ℝ) :
    cuDiffusion sPlus sMinus uMinus uPlus fMinus fPlus fCellL fCellR =
      (sPlus / (2 * (sPlus - sMinus))) • ((2 : ℝ) • fMinus - fCellL - fCellR) -
        (sMinus / (2 * (sPlus - sMinus))) • ((2 : ℝ) • fPlus - fCellL - fCellR) +
        ((sPlus * sMinus) / (sPlus - sMinus)) • (uPlus - uMinus) := rfl

/-- Exact flux-diffusion decomposition: for $s^+ \neq s^-$,
$\widetilde{\mathcal{F}}_{j+1/2}^n = \frac{1}{2}(\widetilde{\bm{F}}(\bar{\bm{U}}_j^n) +
\widetilde{\bm{F}}(\bar{\bm{U}}_{j+1}^n)) + \mathcal{D}_{j+1/2}^n$. -/
theorem centralUpwindFlux_eq_avg_add_cuDiffusion {sPlus sMinus : ℝ} (hne : sPlus ≠ sMinus)
    (uMinus uPlus fMinus fPlus fCellL fCellR : Fin 2 → ℝ) :
    centralUpwindFlux sPlus sMinus uMinus uPlus fMinus fPlus =
      (1 / 2 : ℝ) • (fCellL + fCellR) +
        cuDiffusion sPlus sMinus uMinus uPlus fMinus fPlus fCellL fCellR := by
  have hsub : sPlus - sMinus ≠ 0 := sub_ne_zero.mpr hne
  ext i
  rw [centralUpwindFlux_def, cuDiffusion_def]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hsub]; ring

/-- Exact cell-residual decomposition: substituting the flux-diffusion split into `cuCellResidual`
yields $-D_x \widetilde{\bm{F}}(\bar{\bm{U}}_j^n) -
(\mathcal{D}_{j+1/2}^n - \mathcal{D}_{j-1/2}^n) / \Delta x$. -/
theorem cuCellResidual_eq_neg_centralDiff_sub_diffusion {dx sPlusL sMinusL sPlusR sMinusR : ℝ}
    (hdx : dx ≠ 0) (hneL : sPlusL ≠ sMinusL) (hneR : sPlusR ≠ sMinusR)
    (F : (Fin 2 → ℝ) → Fin 2 → ℝ) (U : ℤ → Fin 2 → ℝ)
    (uMinusL uPlusL uMinusR uPlusR : Fin 2 → ℝ) (j : ℤ) :
    cuCellResidual dx
        (centralUpwindFlux sPlusL sMinusL uMinusL uPlusL (F uMinusL) (F uPlusL))
        (centralUpwindFlux sPlusR sMinusR uMinusR uPlusR (F uMinusR) (F uPlusR)) =
      -centralDiff dx (fun k ↦ F (U k)) j -
        dx⁻¹ • (cuDiffusion sPlusR sMinusR uMinusR uPlusR (F uMinusR) (F uPlusR)
            (F (U j)) (F (U (j + 1))) -
          cuDiffusion sPlusL sMinusL uMinusL uPlusL (F uMinusL) (F uPlusL)
            (F (U (j - 1))) (F (U j))) := by
  rw [centralUpwindFlux_eq_avg_add_cuDiffusion hneL _ _ _ _ (F (U (j - 1))) (F (U j)),
    centralUpwindFlux_eq_avg_add_cuDiffusion hneR _ _ _ _ (F (U j)) (F (U (j + 1))),
    cuCellResidual_def, centralDiff_def]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hdx]; ring

/-- Explicit density-component numerical diffusion formula when evaluated on
`slowSplitFlux γ ε α a`. -/
theorem cuDiffusion_slowSplitFlux_zero (γ ε α a sPlus sMinus : ℝ)
    (ρMinus uMinus ρPlus uPlus ρL uL ρR uR : ℝ) :
    cuDiffusion sPlus sMinus (pipeState ρMinus uMinus) (pipeState ρPlus uPlus)
      (slowSplitFlux γ ε α a (pipeState ρMinus uMinus))
      (slowSplitFlux γ ε α a (pipeState ρPlus uPlus))
      (slowSplitFlux γ ε α a (pipeState ρL uL))
      (slowSplitFlux γ ε α a (pipeState ρR uR)) 0 =
      (α * sPlus / (2 * (sPlus - sMinus))) * (2 * (ρMinus * uMinus) - ρL * uL - ρR * uR) -
        (α * sMinus / (2 * (sPlus - sMinus))) * (2 * (ρPlus * uPlus) - ρL * uL - ρR * uR) +
        (sPlus * sMinus / (sPlus - sMinus)) * (ρPlus - ρMinus) := by
  rw [cuDiffusion_def]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, slowSplitFlux_zero,
    pipeState_zero, pipeState_one]
  ring

/-- Uniform $\varepsilon$-independent $\mathcal{O}(1)$ bound on the density component of
`cuDiffusion` under $\alpha = \varepsilon^b$ ($b \ge 2$, $\varepsilon \in (0, 1]$) and
$s^- \le 0 \le s^+$, $s^- < s^+$. -/
theorem abs_cuDiffusion_rho_le_uniform {γ ε b a sPlus sMinus : ℝ}
    (hε : ε ∈ Ioc 0 1) (hb : 2 ≤ b) (hm : sMinus ≤ 0) (hp : 0 ≤ sPlus) (hlt : sMinus < sPlus)
    (ρMinus uMinus ρPlus uPlus ρL uL ρR uR : ℝ) :
    |cuDiffusion sPlus sMinus (pipeState ρMinus uMinus) (pipeState ρPlus uPlus)
        (slowSplitFlux γ ε (ε ^ b) a (pipeState ρMinus uMinus))
        (slowSplitFlux γ ε (ε ^ b) a (pipeState ρPlus uPlus))
        (slowSplitFlux γ ε (ε ^ b) a (pipeState ρL uL))
        (slowSplitFlux γ ε (ε ^ b) a (pipeState ρR uR)) 0| ≤
      (1 / 2) * |2 * (ρMinus * uMinus) - ρL * uL - ρR * uR| +
        (1 / 2) * |2 * (ρPlus * uPlus) - ρL * uL - ρR * uR| +
        max sPlus (-sMinus) * |ρPlus - ρMinus| := by
  rw [cuDiffusion_slowSplitFlux_zero]
  have hsub_pos : 0 < sPlus - sMinus := sub_pos.mpr hlt
  have hα_nonneg : 0 ≤ ε ^ b := Real.rpow_nonneg hε.1.le b
  have hα_le : ε ^ b ≤ 1 := Real.rpow_le_one hε.1.le hε.2 (by linarith)
  have hw1 : |ε ^ b * sPlus / (2 * (sPlus - sMinus))| ≤ 1 / 2 := by
    rw [abs_of_nonneg (div_nonneg (mul_nonneg hα_nonneg hp) (by positivity))]
    rw [div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have hw2 : |-(ε ^ b * sMinus / (2 * (sPlus - sMinus)))| ≤ 1 / 2 := by
    have heq : -(ε ^ b * sMinus / (2 * (sPlus - sMinus))) =
        ε ^ b * (-sMinus) / (2 * (sPlus - sMinus)) := by ring
    have hpos : 0 ≤ ε ^ b * (-sMinus) / (2 * (sPlus - sMinus)) :=
      div_nonneg (mul_nonneg hα_nonneg (neg_nonneg.mpr hm)) (by positivity)
    rw [heq, abs_of_nonneg hpos, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have hw3 : |sPlus * sMinus / (sPlus - sMinus)| ≤ max sPlus (-sMinus) := by
    have heq : sPlus * sMinus / (sPlus - sMinus) = -(sPlus * (-sMinus) / (sPlus - sMinus)) := by
      ring
    rw [heq, abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg hp (neg_nonneg.mpr hm)) hsub_pos.le)]
    have hle1 : sPlus * (-sMinus) / (sPlus - sMinus) ≤ -sMinus := by
      rw [div_le_iff₀ hsub_pos]; nlinarith
    exact hle1.trans (le_max_right _ _)
  let A := (ε ^ b * sPlus / (2 * (sPlus - sMinus))) * (2 * (ρMinus * uMinus) - ρL * uL - ρR * uR)
  let B := -(ε ^ b * sMinus / (2 * (sPlus - sMinus))) * (2 * (ρPlus * uPlus) - ρL * uL - ρR * uR)
  let C := (sPlus * sMinus / (sPlus - sMinus)) * (ρPlus - ρMinus)
  have hsum : (ε ^ b * sPlus / (2 * (sPlus - sMinus))) *
        (2 * (ρMinus * uMinus) - ρL * uL - ρR * uR) -
      (ε ^ b * sMinus / (2 * (sPlus - sMinus))) *
        (2 * (ρPlus * uPlus) - ρL * uL - ρR * uR) +
      (sPlus * sMinus / (sPlus - sMinus)) * (ρPlus - ρMinus) = A + B + C := by
    dsimp [A, B, C]; ring
  rw [hsum]
  have htr : |A + B + C| ≤ |A| + |B| + |C| := by
    linarith [abs_add_le (A + B) C, abs_add_le A B]
  have hA : |A| ≤ (1 / 2) * |2 * (ρMinus * uMinus) - ρL * uL - ρR * uR| := by
    dsimp [A]; rw [abs_mul]; exact mul_le_mul_of_nonneg_right hw1 (abs_nonneg _)
  have hB : |B| ≤ (1 / 2) * |2 * (ρPlus * uPlus) - ρL * uL - ρR * uR| := by
    dsimp [B]; rw [abs_mul]; exact mul_le_mul_of_nonneg_right hw2 (abs_nonneg _)
  have hC : |C| ≤ max sPlus (-sMinus) * |ρPlus - ρMinus| := by
    dsimp [C]; rw [abs_mul]; exact mul_le_mul_of_nonneg_right hw3 (abs_nonneg _)
  linarith

/-- Leading-order $\mathcal{O}(\varepsilon^{-2})$ upper bound on the momentum component of
`cuDiffusion` for $\varepsilon \in (0, 1]$ and $s^- \le 0 \le s^+$, $s^- < s^+$. -/
theorem abs_cuDiffusion_momentum_le_div_eps_sq {γ ε α a sPlus sMinus : ℝ}
    (hε : ε ∈ Ioc 0 1) (hm : sMinus ≤ 0) (hp : 0 ≤ sPlus) (hlt : sMinus < sPlus)
    {ρMinus uMinus ρPlus uPlus ρL uL ρR uR : ℝ}
    (hρM : ρMinus ≠ 0) (hρP : ρPlus ≠ 0) (hρL : ρL ≠ 0) (hρR : ρR ≠ 0) :
    |cuDiffusion sPlus sMinus (pipeState ρMinus uMinus) (pipeState ρPlus uPlus)
        (slowSplitFlux γ ε α a (pipeState ρMinus uMinus))
        (slowSplitFlux γ ε α a (pipeState ρPlus uPlus))
        (slowSplitFlux γ ε α a (pipeState ρL uL))
        (slowSplitFlux γ ε α a (pipeState ρR uR)) 1| ≤
      ((1 / 2) * |2 * (ρMinus * uMinus ^ 2) - ρL * uL ^ 2 - ρR * uR ^ 2| +
        (1 / 2) * |2 * (ρPlus * uPlus ^ 2) - ρL * uL ^ 2 - ρR * uR ^ 2| +
        (1 / 2) * |2 * (isentropicPressure γ ρMinus - a * ρMinus) -
          (isentropicPressure γ ρL - a * ρL) - (isentropicPressure γ ρR - a * ρR)| +
        (1 / 2) * |2 * (isentropicPressure γ ρPlus - a * ρPlus) -
          (isentropicPressure γ ρL - a * ρL) - (isentropicPressure γ ρR - a * ρR)| +
        max sPlus (-sMinus) * |ρPlus * uPlus - ρMinus * uMinus|) / ε ^ 2 := by
  have hsub_pos : 0 < sPlus - sMinus := sub_pos.mpr hlt
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε.1
  have hε2_le : ε ^ 2 ≤ 1 := by nlinarith [hε.1, hε.2]
  rw [cuDiffusion_def]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    slowSplitFlux_pipeState_one hρM, slowSplitFlux_pipeState_one hρP,
    slowSplitFlux_pipeState_one hρL, slowSplitFlux_pipeState_one hρR,
    slowMomentumFlux_def, pipeState_one]
  let pM := isentropicPressure γ ρMinus - a * ρMinus
  let pP := isentropicPressure γ ρPlus - a * ρPlus
  let pL := isentropicPressure γ ρL - a * ρL
  let pR := isentropicPressure γ ρR - a * ρR
  have hw1 : sPlus / (2 * (sPlus - sMinus)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
  have hw2 : (-sMinus) / (2 * (sPlus - sMinus)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
  have hw3 : |sPlus * sMinus / (sPlus - sMinus)| ≤ max sPlus (-sMinus) := by
    have heq : sPlus * sMinus / (sPlus - sMinus) = -(sPlus * (-sMinus) / (sPlus - sMinus)) := by
      ring
    rw [heq, abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg hp (neg_nonneg.mpr hm)) hsub_pos.le)]
    have hle1 : sPlus * (-sMinus) / (sPlus - sMinus) ≤ -sMinus := by
      rw [div_le_iff₀ hsub_pos]; nlinarith
    exact hle1.trans (le_max_right _ _)
  have hsplit : (sPlus / (2 * (sPlus - sMinus))) *
        (2 * (ρMinus * uMinus ^ 2 + pM / ε ^ 2) - (ρL * uL ^ 2 + pL / ε ^ 2) -
          (ρR * uR ^ 2 + pR / ε ^ 2)) -
      (sMinus / (2 * (sPlus - sMinus))) *
        (2 * (ρPlus * uPlus ^ 2 + pP / ε ^ 2) - (ρL * uL ^ 2 + pL / ε ^ 2) -
          (ρR * uR ^ 2 + pR / ε ^ 2)) +
      (sPlus * sMinus / (sPlus - sMinus)) * (ρPlus * uPlus - ρMinus * uMinus) =
      (sPlus / (2 * (sPlus - sMinus))) * (2 * (ρMinus * uMinus ^ 2) - ρL * uL ^ 2 - ρR * uR ^ 2) +
      ((-sMinus) / (2 * (sPlus - sMinus))) *
        (2 * (ρPlus * uPlus ^ 2) - ρL * uL ^ 2 - ρR * uR ^ 2) +
      ((sPlus / (2 * (sPlus - sMinus))) * (2 * pM - pL - pR)) / ε ^ 2 +
      (((-sMinus) / (2 * (sPlus - sMinus))) * (2 * pP - pL - pR)) / ε ^ 2 +
      (sPlus * sMinus / (sPlus - sMinus)) * (ρPlus * uPlus - ρMinus * uMinus) := by ring
  change |(sPlus / (2 * (sPlus - sMinus))) *
        (2 * (ρMinus * uMinus ^ 2 + pM / ε ^ 2) - (ρL * uL ^ 2 + pL / ε ^ 2) -
          (ρR * uR ^ 2 + pR / ε ^ 2)) -
      (sMinus / (2 * (sPlus - sMinus))) *
        (2 * (ρPlus * uPlus ^ 2 + pP / ε ^ 2) - (ρL * uL ^ 2 + pL / ε ^ 2) -
          (ρR * uR ^ 2 + pR / ε ^ 2)) +
      (sPlus * sMinus / (sPlus - sMinus)) * (ρPlus * uPlus - ρMinus * uMinus)| ≤
    ((1 / 2) * |2 * (ρMinus * uMinus ^ 2) - ρL * uL ^ 2 - ρR * uR ^ 2| +
      (1 / 2) * |2 * (ρPlus * uPlus ^ 2) - ρL * uL ^ 2 - ρR * uR ^ 2| +
      (1 / 2) * |2 * pM - pL - pR| + (1 / 2) * |2 * pP - pL - pR| +
      max sPlus (-sMinus) * |ρPlus * uPlus - ρMinus * uMinus|) / ε ^ 2
  rw [hsplit]
  have hle_div : ∀ x : ℝ, 0 ≤ x → x ≤ x / ε ^ 2 := fun x hx ↦ by
    rw [le_div_iff₀ hε2_pos]; nlinarith
  let t1 := (sPlus / (2 * (sPlus - sMinus))) *
    (2 * (ρMinus * uMinus ^ 2) - ρL * uL ^ 2 - ρR * uR ^ 2)
  let t2 := ((-sMinus) / (2 * (sPlus - sMinus))) *
    (2 * (ρPlus * uPlus ^ 2) - ρL * uL ^ 2 - ρR * uR ^ 2)
  let t3 := ((sPlus / (2 * (sPlus - sMinus))) * (2 * pM - pL - pR)) / ε ^ 2
  let t4 := (((-sMinus) / (2 * (sPlus - sMinus))) * (2 * pP - pL - pR)) / ε ^ 2
  let t5 := (sPlus * sMinus / (sPlus - sMinus)) * (ρPlus * uPlus - ρMinus * uMinus)
  have htr : |t1 + t2 + t3 + t4 + t5| ≤ |t1| + |t2| + |t3| + |t4| + |t5| := by
    linarith [abs_add_le (t1 + t2 + t3 + t4) t5, abs_add_le (t1 + t2 + t3) t4,
      abs_add_le (t1 + t2) t3, abs_add_le t1 t2]
  have ht1 : |t1| ≤
      ((1 / 2) * |2 * (ρMinus * uMinus ^ 2) - ρL * uL ^ 2 - ρR * uR ^ 2|) / ε ^ 2 := by
    refine LE.le.trans ?_ (hle_div _ (by positivity))
    dsimp [t1]; rw [abs_mul, abs_of_nonneg (div_nonneg hp (by positivity))]
    exact mul_le_mul_of_nonneg_right hw1 (abs_nonneg _)
  have ht2 : |t2| ≤
      ((1 / 2) * |2 * (ρPlus * uPlus ^ 2) - ρL * uL ^ 2 - ρR * uR ^ 2|) / ε ^ 2 := by
    refine LE.le.trans ?_ (hle_div _ (by positivity))
    dsimp [t2]; rw [abs_mul, abs_of_nonneg (div_nonneg (neg_nonneg.mpr hm) (by positivity))]
    exact mul_le_mul_of_nonneg_right hw2 (abs_nonneg _)
  have ht3 : |t3| ≤ ((1 / 2) * |2 * pM - pL - pR|) / ε ^ 2 := by
    dsimp [t3]
    rw [abs_div, abs_of_pos hε2_pos, abs_mul, abs_of_nonneg (div_nonneg hp (by positivity))]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hw1 (abs_nonneg _)) hε2_pos.le
  have ht4 : |t4| ≤ ((1 / 2) * |2 * pP - pL - pR|) / ε ^ 2 := by
    dsimp [t4]; rw [abs_div, abs_of_pos hε2_pos, abs_mul,
      abs_of_nonneg (div_nonneg (neg_nonneg.mpr hm) (by positivity))]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hw2 (abs_nonneg _)) hε2_pos.le
  have ht5 : |t5| ≤ (max sPlus (-sMinus) * |ρPlus * uPlus - ρMinus * uMinus|) / ε ^ 2 := by
    refine LE.le.trans ?_ (hle_div _ (by positivity))
    dsimp [t5]; rw [abs_mul]; exact mul_le_mul_of_nonneg_right hw3 (abs_nonneg _)
  calc |t1 + t2 + t3 + t4 + t5|
    _ ≤ ((1 / 2) * |2 * (ρMinus * uMinus ^ 2) - ρL * uL ^ 2 - ρR * uR ^ 2|) / ε ^ 2 +
        ((1 / 2) * |2 * (ρPlus * uPlus ^ 2) - ρL * uL ^ 2 - ρR * uR ^ 2|) / ε ^ 2 +
        ((1 / 2) * |2 * pM - pL - pR|) / ε ^ 2 + ((1 / 2) * |2 * pP - pL - pR|) / ε ^ 2 +
        (max sPlus (-sMinus) * |ρPlus * uPlus - ρMinus * uMinus|) / ε ^ 2 := by linarith
    _ = ((1 / 2) * |2 * (ρMinus * uMinus ^ 2) - ρL * uL ^ 2 - ρR * uR ^ 2| +
        (1 / 2) * |2 * (ρPlus * uPlus ^ 2) - ρL * uL ^ 2 - ρR * uR ^ 2| +
        (1 / 2) * |2 * pM - pL - pR| + (1 / 2) * |2 * pP - pL - pR| +
        max sPlus (-sMinus) * |ρPlus * uPlus - ρMinus * uMinus|) / ε ^ 2 := by ring

/-- Exact $\varepsilon^2$-cancellation of an $\mathcal{O}(\varepsilon^{-2} \Delta x^2)$ momentum
numerical diffusion term under division by $\Psi_j^n$: for $|u| \ge u_{\min} > 0$,
$|(\Delta t \cdot E) / \Psi^n| \le \frac{2 M}{C_\delta \kappa u_{\min}} \Delta x^2$. -/
theorem abs_dt_mul_div_imexPsi_le_of_div_eps_sq {dt Cδ κ ε u uMin M dx diffErr : ℝ}
    (hdt : 0 < dt) (hC : 0 < Cδ) (hκ : 0 < κ) (hε : 0 < ε) (huMin : 0 < uMin)
    (hu : uMin ≤ |u|) (hM : 0 ≤ M) (herr : |diffErr| ≤ M * dx ^ 2 / ε ^ 2) :
    |(dt * diffErr) / imexPsi dt Cδ κ ε u| ≤ (2 * M / (Cδ * κ * uMin)) * dx ^ 2 := by
  have hpsi_pos : 0 < imexPsi dt Cδ κ ε u := imexPsi_pos hdt.le hC.le hκ.le ε u
  have hpsi_ge : dt * (Cδ * κ / (2 * ε ^ 2)) * uMin ≤ imexPsi dt Cδ κ ε u := by
    rw [imexPsi_def]; linarith [mul_le_mul_of_nonneg_left hu
      (show 0 ≤ dt * (Cδ * κ / (2 * ε ^ 2)) by positivity)]
  rw [abs_div, abs_mul, abs_of_pos hdt, abs_of_pos hpsi_pos]
  calc dt * |diffErr| / imexPsi dt Cδ κ ε u
    _ ≤ dt * (M * dx ^ 2 / ε ^ 2) / imexPsi dt Cδ κ ε u :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left herr hdt.le) hpsi_pos.le
    _ ≤ dt * (M * dx ^ 2 / ε ^ 2) / (dt * (Cδ * κ / (2 * ε ^ 2)) * uMin) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hpsi_ge
    _ = (2 * M / (Cδ * κ * uMin)) * dx ^ 2 := by
        field_simp [hdt.ne', hC.ne', hκ.ne', hε.ne', huMin.ne']

/-- Companion $\varepsilon^2$-cancellation bound without the $\Delta t$ factor:
$|E / \Psi^n| \le \frac{2 M}{\Delta t\, C_\delta \kappa u_{\min}} \Delta x^2$. -/
theorem abs_div_imexPsi_le_of_div_eps_sq {dt Cδ κ ε u uMin M dx diffErr : ℝ}
    (hdt : 0 < dt) (hC : 0 < Cδ) (hκ : 0 < κ) (hε : 0 < ε) (huMin : 0 < uMin)
    (hu : uMin ≤ |u|) (hM : 0 ≤ M) (herr : |diffErr| ≤ M * dx ^ 2 / ε ^ 2) :
    |diffErr / imexPsi dt Cδ κ ε u| ≤ (2 * M / (dt * Cδ * κ * uMin)) * dx ^ 2 := by
  have hdiv := div_le_div_of_nonneg_right
    (abs_dt_mul_div_imexPsi_le_of_div_eps_sq hdt hC hκ hε huMin hu hM herr) hdt.le
  rwa [show |(dt * diffErr) / imexPsi dt Cδ κ ε u| / dt = |diffErr / imexPsi dt Cδ κ ε u| by
    rw [mul_div_assoc, abs_mul, abs_of_pos hdt, mul_div_cancel_left₀ _ hdt.ne'],
    show (2 * M / (Cδ * κ * uMin)) * dx ^ 2 / dt =
      (2 * M / (dt * Cδ * κ * uMin)) * dx ^ 2 by
      field_simp [hdt.ne', hC.ne', hκ.ne', huMin.ne']] at hdiv

/-- Non-degenerate intended-domain witness ($\gamma = 5/3$, $N = 3$, $\varepsilon = 1/10$,
$\theta = 13/10$, $\nu = 9/20$) simultaneously satisfying strict subsonic admissibility, positive
reconstructed densities, strict row diagonal dominance, positive definiteness, $\ell_\infty$
inverse stability, and the AP CFL condition. -/
theorem exists_subsonic_ap_discretization_witness :
    ∃ (γ ε θ ν dx μ : ℝ) (φ : Fin 4 → ℝ) (ρCell uCell : Fin 3 → ℝ),
      γ = 5 / 3 ∧ ε = 1 / 10 ∧ θ ∈ Icc 1 2 ∧
      (∀ j : Fin 3, IsStrictlySubsonicState γ ε (ρCell j) (uCell j)) ∧
      0 < reconstructRightMinusScalar θ dx (ρCell 0) (ρCell 1) (ρCell 2) ∧
      0 < reconstructLeftPlusScalar θ dx (ρCell 0) (ρCell 1) (ρCell 2) ∧
      (ellipticDensityMatrix 3 μ φ).IsStrictlyRowDiagDominant ∧
      (ellipticDensityMatrix 3 μ φ).PosDef ∧
      (∀ rhs : Fin 3 → ℝ, ‖(ellipticDensityMatrix 3 μ φ)⁻¹ *ᵥ rhs‖ ≤ ‖rhs‖) ∧
      SatisfiesCFLCondition (apCflStep ν dx 2) dx 2 ν := by
  let φ : Fin 4 → ℝ := fun _ ↦ imexPhi 2 2
  have hφ_nonneg : ∀ m : Fin 4, 0 ≤ φ m := fun _ ↦
    (imexPhi_pos_and_le_one (by norm_num) (by norm_num)).1.le
  have hsqrt : (1 : ℝ) < Real.sqrt (5 / 3) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  refine ⟨5 / 3, 1 / 10, 13 / 10, 9 / 20, 1 / 10, 1, φ, ![1, 1, 1], ![1 / 2, 1 / 2, 1 / 2],
    rfl, rfl, ⟨by norm_num, by norm_num⟩, ?_,
    (reconstructScalar_pos ⟨by norm_num, by norm_num⟩ (by norm_num) one_pos one_pos one_pos).2,
    (reconstructScalar_pos ⟨by norm_num, by norm_num⟩ (by norm_num) one_pos one_pos one_pos).1,
    isStrictlyRowDiagDominant_ellipticDensityMatrix zero_le_one hφ_nonneg,
    posDef_ellipticDensityMatrix zero_le_one hφ_nonneg,
    norm_inv_ellipticDensityMatrix_mulVec_le zero_le_one hφ_nonneg,
    satisfiesCFLCondition_apCflStep (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  intro j; fin_cases j <;>
  · rw [isStrictlySubsonicState_iff]; dsimp
    rw [isentropicSoundSpeed_eq_sqrt_div, isentropicPressureDeriv_one]
    refine ⟨one_pos, ?_⟩
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      show Real.sqrt (5 / 3) / (1 / 10 : ℝ) = 10 * Real.sqrt (5 / 3) by ring]
    linarith

end StabilityAndDiffusion

end ConservationLaw.PipeNetwork
