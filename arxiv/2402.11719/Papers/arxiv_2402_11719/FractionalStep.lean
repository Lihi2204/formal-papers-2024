module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bodhinanda Chandra, Ryota Hashimoto, Ken
   Kamrin, Kenichi Soga, "Mixed material point method formulation, stabilization, and validation
   for a unified analysis of free-surface and seepage flow", arXiv:2402.11719 (v1),
   https://arxiv.org/abs/2402.11719, DOI: https://doi.org/10.1016/j.jcp.2024.113457. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_11719.ContinuumBalance
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Chorin Fractional-Step MPM Scheme and Permeability Time-Step Stability

This module formalizes the Chorin fractional-step (predictor–pressure-Poisson–corrector) scheme
for coupled free-surface and porous-media Material Point Method (MPM) simulations in
`arXiv:2402.11719v1` (Chandra, Hashimoto, Kamrin, and Soga) under standard Lean axioms, together
with the permeability-controlled critical time-step analysis explaining explicit fractional-step
blow-up versus implicit Newmark-$\beta$ stability:

1. **Strong-form Chorin predictor–corrector and pressure Poisson projection**: strong-form
   predictor and corrector momentum residuals, intermediate-velocity elimination back to the
   semi-discrete unified momentum balance, the variable-porosity pressure Poisson operator
   $\nabla \cdot (\theta \nabla p^{n+1}) = (\rho / \Delta t) \nabla \cdot (\theta
   \dot{\boldsymbol{u}}^*)$, and exact equivalence between the pressure Poisson equation and
   solenoidal projected flux $\nabla \cdot (\theta \dot{\boldsymbol{u}}^{n+1}) = 0$.
2. **Weak-form predictor–corrector and Gauss–Green derivation of the weak PPE**: Frobenius matrix
   inner product contraction, weak predictor, corrector, and pressure Poisson residuals on general
   Gauss–Green boundary domains with mixed Dirichlet/Neumann boundary partitions
   $\partial\Omega = \Gamma_D \cup \Gamma_N$ (modeling free-surface pressure pinning on $\Gamma_D$
   and prescribed traction on $\Gamma_N$), rigorous derivation of the weak predictor and weak
   pressure Poisson equations via Gauss's divergence theorem, bounded-domain specializations, and
   concrete three-dimensional mixed-hemisphere verification on open Euclidean balls
   $B(x_0, R) \subset \mathbb{R}^3$.
3. **Fully discrete MPM predictor–PPE–corrector operators and matrix properties**: nodal internal,
   external, and Darcy–Forchheimer drag forces, explicit predictor acceleration and velocity
   updates, the discrete porosity-weighted pressure Laplacian $\boldsymbol{L}$, divergence
   $\boldsymbol{D}$, and gradient $\boldsymbol{G}$ operators, symmetry, quadratic-form positive
   semi-definiteness, and constant-pressure nullspace of $\boldsymbol{L}$ (necessitating
   free-surface Dirichlet pressure pinning), and the discrete corrector acceleration splitting.
4. **Permeability time-step restriction versus unconditional implicit Newmark-$\beta$ stability**:
   exact stability threshold $\Delta t \le 2 / \widetilde{A} = 2 K / (\theta g)$ and supercritical
   geometric blow-up for explicit linear-Darcy stepping, concrete verification of Set 1
   convergence ($\Delta t = 10^{-3}\,\mathrm{s}$) versus Set 2 sandy-loam blow-up
   ($\Delta t_{\mathrm{crit}} < 2 \times 10^{-6}\,\mathrm{s} < 10^{-5}\,\mathrm{s}$ at
   $\Delta t = 1\,\mathrm{s}$), and unconditional strict contraction across all $\Delta t > 0$ for
   implicit Newmark-$\beta$ stepping whenever $\gamma_N \ge 1 / 2$ (with sharpness for
   $\gamma_N < 1 / 2$ and monotone damping at $\gamma_N = 1$).

## Main declarations

* `fracStepPredictorResidual`, `fracStepCorrectorResidual`, `pressurePoissonLHS`,
  `pressurePoissonRHS`, `fracStep_eliminate_intermediate`,
  `continuityResidual_eq_zero_iff_pressurePoisson`
* `weakPredictorResidual`, `weakCorrectorResidual`, `weakPressurePoissonResidual`,
  `weakPredictor_of_strong`, `weakCorrector_of_strong`, `weakPressurePoisson_of_strong`,
  `weakPressurePoisson_of_bounded`, `weakPressurePoisson_of_solenoidal_corrector`,
  `weakPressurePoisson_ball3`, `weakPressurePoisson_ball3_mixed_witness`
* `mpmInternalForce`, `mpmExternalForce`, `mpmDragForce`, `mpmPredictorAcc`, `mpmPredictorVel`,
  `ppeLaplacianMatrix`, `ppeDivergenceMatrix`, `ppeGradientMatrix`, `mpmCorrectorVel`,
  `mpmCorrectorAcc`, `ppeLaplacianMatrix_isSymm`, `ppeLaplacianMatrix_quadForm_nonneg`,
  `ppeLaplacianMatrix_mulVec_ones`, `mpmCorrectorVel_diff_div_dt`
* `explicitSeepageStep`, `explicitSeepage_stable_iff`, `explicitSeepage_blowup_of_gt`,
  `table2_set2_sandyLoam_blowup`, `implicitNewmarkSeepageStep`, `implicitNewmarkSeepageAmp`,
  `implicitNewmarkSeepageAmp_abs_lt_one`, `implicitNewmarkSeepage_tendsto`

## Source correspondence

Corresponds to `article.tex` (`arXiv:2402.11719v1`):
* `\label{app:fractional_step}`, `\label{eq:predictor}`, `\label{eq:corrector}`,
  `\label{eq:PPE}` — `fracStepPredictorResidual`, `fracStepCorrectorResidual`,
  `pressurePoissonLHS`, `pressurePoissonRHS`, `fracStepCorrectorResidual_eq_zero_iff_flux`,
  `fracStep_eliminate_intermediate`, `fracStep_unifiedEquilibriumResidual_eq_zero`,
  `continuityResidual_eq_zero_iff_pressurePoisson_of_flux_open`,
  `continuityResidual_eq_zero_iff_pressurePoisson`.
* `\label{eq:inc_predictora_weak}`, `\label{eq:inc_correctora_weak}`, `\label{eq:PPE_weak}` —
  `weakPredictorResidual`, `weakCorrectorResidual`, `weakPressurePoissonResidual`,
  `weakPredictor_of_strong`, `weakCorrector_of_strong`, `weakPressurePoisson_of_strong`,
  `weakPressurePoisson_of_bounded`, `weakPressurePoisson_of_solenoidal_corrector`,
  `weakPressurePoisson_ball3`, `weakPressurePoisson_ball3_mixed_witness`.
* `\label{eq:predictor_mpm}`, `\label{eq:predictor_mpm_vel}`, `\label{eq:ext_int_drag_forces}`,
  `\label{eq:ppe_matrix}`, `\label{eq:divergence_matrix_mpm}`, `\label{eq:corrector_mpm}`,
  `\label{eq:gradient_matrix_mpm}`, `\label{eq:corrector_mpm_acc}` —
  `mpmInternalForce`, `mpmExternalForce`, `mpmDragForce`, `mpmPredictorAcc`, `mpmPredictorVel`,
  `ppeLaplacianMatrix`, `ppeDivergenceMatrix`, `ppeGradientMatrix`, `mpmCorrectorVel`,
  `mpmCorrectorAcc`, `ppeLaplacianMatrix_isSymm`, `ppeLaplacianMatrix_quadForm_eq`,
  `ppeLaplacianMatrix_quadForm_nonneg`, `ppeLaplacianMatrix_mulVec_ones`,
  `ppeLaplacianMatrix_mulVec_add_const`, `mpmCorrectorVel_diff_div_dt`.
* `\label{subsubsec:1d_case6}`, `\label{tab:3.1.6_cases}`, `\label{fig:3.1.6_results}`,
  `\label{eq:linearization_kinematics}` —
  `explicitSeepageStep`, `explicitSeepage_stable_iff`, `explicitSeepage_strict_contraction_iff`,
  `explicitCriticalTimeStep_hydCond`, `explicitSeepage_blowup_of_gt`,
  `table2_set1_both_layers_converge`, `table2_set2_sandyLoam_blowup`,
  `implicitNewmarkSeepageStep`, `implicitNewmarkSeepageAmp`, `implicitNewmarkSeepageStep_iff`,
  `implicitNewmarkSeepageAmp_abs_lt_one`, `implicitNewmarkSeepage_tendsto`,
  `implicitNewmarkSeepageAmp_gamma_one`.

-/

public section

noncomputable section

open Filter Metric MeasureTheory Set
open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2402_11719

private lemma euclidean_sum_apply {ι : Type*} {d : ℕ} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (∑ a ∈ s, f a) i = ∑ a ∈ s, f a i := by
  exact map_sum (EuclideanSpace.proj i) f s

/-! ### Strong-Form Chorin Predictor–Corrector and Pressure Poisson Projection -/

section StrongFormProjection

variable {d : ℕ}

/-- Strong-form Chorin predictor momentum residual
$(\theta \rho / \Delta t)(\dot{\boldsymbol{u}}^* - \dot{\boldsymbol{u}}^n) -
(\nabla \cdot \boldsymbol{s}^n + \theta \rho \boldsymbol{b}^n -
\theta \rho (\widetilde{A} + \widetilde{B} \|\dot{\boldsymbol{u}}^n\|)
\dot{\boldsymbol{u}}^n)$. -/
def fracStepPredictorResidual (θ : EuclideanSpace ℝ (Fin d) → ℝ) (ρ Δt : ℝ)
    (uDotStar uDotCurr bCurr : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (sCurr : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (A_tilde B_tilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (θ x * ρ / Δt) • (uDotStar x - uDotCurr x) - (tensorDiv sCurr x + (θ x * ρ) • bCurr x -
    (θ x * ρ * (A_tilde x + B_tilde x * ‖uDotCurr x‖)) • uDotCurr x)

theorem fracStepPredictorResidual_def (θ : EuclideanSpace ℝ (Fin d) → ℝ) (ρ Δt : ℝ)
    (uDotStar uDotCurr bCurr : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (sCurr : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (A_tilde B_tilde : EuclideanSpace ℝ (Fin d) → ℝ) :
    fracStepPredictorResidual θ ρ Δt uDotStar uDotCurr bCurr sCurr A_tilde B_tilde = fun x ↦
      (θ x * ρ / Δt) • (uDotStar x - uDotCurr x) - (tensorDiv sCurr x + (θ x * ρ) • bCurr x -
        (θ x * ρ * (A_tilde x + B_tilde x * ‖uDotCurr x‖)) • uDotCurr x) := by rfl

@[simp, grind =] theorem fracStepPredictorResidual_apply
    (θ : EuclideanSpace ℝ (Fin d) → ℝ) (ρ Δt : ℝ)
    (uDotStar uDotCurr bCurr : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (sCurr : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (A_tilde B_tilde : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    fracStepPredictorResidual θ ρ Δt uDotStar uDotCurr bCurr sCurr A_tilde B_tilde x i =
      (θ x * ρ / Δt) * (uDotStar x i - uDotCurr x i) -
        (tensorDiv sCurr x i + (θ x * ρ) * bCurr x i -
          (θ x * ρ * (A_tilde x + B_tilde x * ‖uDotCurr x‖)) * uDotCurr x i) := by
  simp [fracStepPredictorResidual_def]

/-- `fracStepPredictorResidual` expressed in terms of `simplifiedDragForce`. -/
theorem fracStepPredictorResidual_eq_simplifiedDragForce
    (θ : EuclideanSpace ℝ (Fin d) → ℝ) (ρ Δt : ℝ)
    (uDotStar uDotCurr bCurr : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (sCurr : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (A_tilde B_tilde : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fracStepPredictorResidual θ ρ Δt uDotStar uDotCurr bCurr sCurr A_tilde B_tilde x =
      (θ x * ρ / Δt) • (uDotStar x - uDotCurr x) - (tensorDiv sCurr x + (θ x * ρ) • bCurr x +
        simplifiedDragForce (θ x) ρ (A_tilde x) (B_tilde x) (uDotCurr x)) := by
  ext i
  simp only [fracStepPredictorResidual_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
    simplifiedDragForce_apply, smul_eq_mul]; ring

/-- Strong-form Chorin pressure-projection corrector residual
$(\theta \rho / \Delta t)(\dot{\boldsymbol{u}}^{n+1} - \dot{\boldsymbol{u}}^*) +
\theta \nabla p^{n+1}$. -/
def fracStepCorrectorResidual (θ : EuclideanSpace ℝ (Fin d) → ℝ) (ρ Δt : ℝ)
    (uDotNext uDotStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (pNext : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (θ x * ρ / Δt) • (uDotNext x - uDotStar x) + θ x • gradient pNext x

theorem fracStepCorrectorResidual_def (θ : EuclideanSpace ℝ (Fin d) → ℝ) (ρ Δt : ℝ)
    (uDotNext uDotStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (pNext : EuclideanSpace ℝ (Fin d) → ℝ) :
    fracStepCorrectorResidual θ ρ Δt uDotNext uDotStar pNext = fun x ↦
      (θ x * ρ / Δt) • (uDotNext x - uDotStar x) + θ x • gradient pNext x := by rfl

@[simp, grind =] theorem fracStepCorrectorResidual_apply
    (θ : EuclideanSpace ℝ (Fin d) → ℝ) (ρ Δt : ℝ)
    (uDotNext uDotStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (pNext : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    fracStepCorrectorResidual θ ρ Δt uDotNext uDotStar pNext x i =
      (θ x * ρ / Δt) * (uDotNext x i - uDotStar x i) + θ x * gradient pNext x i := by
  simp [fracStepCorrectorResidual_def]

/-- For $\rho \neq 0$ and $\Delta t \neq 0$, vanishing of `fracStepCorrectorResidual` at $x$ is
equivalent to the porosity-weighted Darcy flux projection
$\theta \dot{\boldsymbol{u}}^{n+1} = \theta \dot{\boldsymbol{u}}^* -
(\Delta t / \rho) \theta \nabla p^{n+1}$. -/
theorem fracStepCorrectorResidual_eq_zero_iff_flux
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} {ρ Δt : ℝ} (hρ : ρ ≠ 0) (hΔt : Δt ≠ 0)
    (uDotNext uDotStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (pNext : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fracStepCorrectorResidual θ ρ Δt uDotNext uDotStar pNext x = 0 ↔
      θ x • uDotNext x = θ x • uDotStar x - (Δt / ρ) • (θ x • gradient pNext x) := by
  constructor
  · intro hc; ext i
    have hci : (θ x * ρ / Δt) * (uDotNext x i - uDotStar x i) + θ x * gradient pNext x i = 0 := by
      simpa only [fracStepCorrectorResidual_apply, PiLp.zero_apply] using
        congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hc
    have hmul := congrArg ((Δt / ρ) * ·) hci
    have hsimp : (Δt / ρ) * ((θ x * ρ / Δt) * (uDotNext x i - uDotStar x i)) =
        θ x * (uDotNext x i - uDotStar x i) := by field_simp [hρ, hΔt]
    rw [mul_add, hsimp, mul_zero] at hmul
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; linarith
  · intro hflux; ext i
    have hfi : θ x * uDotNext x i =
        θ x * uDotStar x i - (Δt / ρ) * (θ x * gradient pNext x i) := by
      simpa only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using
        congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hflux
    have hmul := congrArg ((ρ / Δt) * ·)
      (show θ x * (uDotNext x i - uDotStar x i) = -(Δt / ρ) * (θ x * gradient pNext x i) by
        linarith)
    simp only [fracStepCorrectorResidual_apply, PiLp.zero_apply]
    have h1 : (θ x * ρ / Δt) * (uDotNext x i - uDotStar x i) =
        (ρ / Δt) * (θ x * (uDotNext x i - uDotStar x i)) := by ring
    have h2 : (ρ / Δt) * (-(Δt / ρ) * (θ x * gradient pNext x i)) =
        -(θ x * gradient pNext x i) := by field_simp [hρ, hΔt]
    rw [h1, hmul, h2]; ring

/-- Adding the strong-form predictor and corrector equations eliminates $\dot{\boldsymbol{u}}^*$
and recovers the semi-discrete porous momentum balance. -/
theorem fracStep_eliminate_intermediate {θ pNext A_tilde B_tilde : EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ Δt : ℝ}
    {uDotNext uDotStar uDotCurr bCurr : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {sCurr : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hpred : fracStepPredictorResidual θ ρ Δt uDotStar uDotCurr bCurr sCurr A_tilde B_tilde x = 0)
    (hcorr : fracStepCorrectorResidual θ ρ Δt uDotNext uDotStar pNext x = 0) :
    (θ x * ρ / Δt) • (uDotNext x - uDotCurr x) =
      tensorDiv sCurr x + (θ x * ρ) • bCurr x -
        (θ x * ρ * (A_tilde x + B_tilde x * ‖uDotCurr x‖)) • uDotCurr x -
        θ x • gradient pNext x := by
  ext i
  have hp := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hpred
  have hc := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hcorr
  simp only [fracStepPredictorResidual_apply, fracStepCorrectorResidual_apply, PiLp.zero_apply]
    at hp hc
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith

/-- Eliminating $\dot{\boldsymbol{u}}^*$ between the predictor and corrector steps yields zero
`unifiedEquilibriumResidual` with discrete acceleration
$(\dot{\boldsymbol{u}}^{n+1} - \dot{\boldsymbol{u}}^n) / \Delta t$. -/
theorem fracStep_unifiedEquilibriumResidual_eq_zero
    {θ pNext A_tilde B_tilde : EuclideanSpace ℝ (Fin d) → ℝ} {ρ Δt : ℝ}
    {uDotNext uDotStar uDotCurr bCurr : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {sCurr : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hpred : fracStepPredictorResidual θ ρ Δt uDotStar uDotCurr bCurr sCurr A_tilde B_tilde x = 0)
    (hcorr : fracStepCorrectorResidual θ ρ Δt uDotNext uDotStar pNext x = 0) :
    unifiedEquilibriumResidual θ ρ (fun y ↦ Δt⁻¹ • (uDotNext y - uDotCurr y)) bCurr uDotCurr
      pNext sCurr A_tilde B_tilde x = 0 := by
  ext i
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i)
    (fracStep_eliminate_intermediate hpred hcorr)
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi
  simp only [unifiedEquilibriumResidual_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
    smul_eq_mul]
  linarith [show (θ x * ρ) * (Δt⁻¹ * (uDotNext x i - uDotCurr x i) - bCurr x i) =
    (θ x * ρ / Δt) * (uDotNext x i - uDotCurr x i) - (θ x * ρ) * bCurr x i by
      rw [div_eq_mul_inv]; ring]

/-- Left-hand side $\nabla \cdot (\theta \nabla p)(x)$ of the variable-porosity pressure Poisson
equation. -/
def pressurePoissonLHS (θ p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderivDivergence (fun y ↦ θ y • gradient p y) x

theorem pressurePoissonLHS_def (θ p : EuclideanSpace ℝ (Fin d) → ℝ) :
    pressurePoissonLHS θ p = fun x ↦ fderivDivergence (fun y ↦ θ y • gradient p y) x := by rfl

@[grind =] theorem pressurePoissonLHS_apply (θ p : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    pressurePoissonLHS θ p x = fderivDivergence (fun y ↦ θ y • gradient p y) x := by rfl

@[simp] theorem pressurePoissonLHS_const_right (θ : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : pressurePoissonLHS θ (fun _ ↦ c) x = 0 := by
  simp [pressurePoissonLHS_apply, gradient_fun_const, fderivDivergence_apply]

/-- Right-hand side $(\rho / \Delta t) \nabla \cdot (\theta \dot{\boldsymbol{u}}^*)(x)$ of the
variable-porosity pressure Poisson equation. -/
def pressurePoissonRHS (ρ Δt : ℝ) (θ : EuclideanSpace ℝ (Fin d) → ℝ)
    (uDotStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (ρ / Δt) * fderivDivergence (fun y ↦ θ y • uDotStar y) x

theorem pressurePoissonRHS_def (ρ Δt : ℝ) (θ : EuclideanSpace ℝ (Fin d) → ℝ)
    (uDotStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    pressurePoissonRHS ρ Δt θ uDotStar =
      fun x ↦ (ρ / Δt) * fderivDivergence (fun y ↦ θ y • uDotStar y) x := by rfl

@[grind =] theorem pressurePoissonRHS_apply (ρ Δt : ℝ) (θ : EuclideanSpace ℝ (Fin d) → ℝ)
    (uDotStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    pressurePoissonRHS ρ Δt θ uDotStar x =
      (ρ / Δt) * fderivDivergence (fun y ↦ θ y • uDotStar y) x := by rfl

/-- `pressurePoissonRHS` equals $(\rho / \Delta t)$ times `continuityResidual θ uDotStar`. -/
theorem pressurePoissonRHS_eq_mul_continuityResidual (ρ Δt : ℝ) (θ : EuclideanSpace ℝ (Fin d) → ℝ)
    (uDotStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    pressurePoissonRHS ρ Δt θ uDotStar x = (ρ / Δt) * continuityResidual θ uDotStar x := by
  rw [pressurePoissonRHS_apply, continuityResidual_apply]

@[simp, grind =] theorem pressurePoissonRHS_zero_right (ρ Δt : ℝ)
    (θ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    pressurePoissonRHS ρ Δt θ (fun _ ↦ 0) x = 0 := by
  simp [pressurePoissonRHS_apply, fderivDivergence_apply]

/-- Exact divergence identity relating $\nabla \cdot (\theta \dot{\boldsymbol{u}}^{n+1})$,
$\nabla \cdot (\theta \dot{\boldsymbol{u}}^*)$, and $\nabla \cdot (\theta \nabla p^{n+1})$ when
the projected flux relation holds on an open neighborhood $U$ of $x$. -/
theorem continuityResidual_corrector_eq {θ pNext : EuclideanSpace ℝ (Fin d) → ℝ} {ρ Δt : ℝ}
    {uDotNext uDotStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {U : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hU : IsOpen U) (hx : x ∈ U)
    (hflux : ∀ y ∈ U,
      θ y • uDotNext y = θ y • uDotStar y - (Δt / ρ) • (θ y • gradient pNext y))
    (huStar : DifferentiableAt ℝ (fun y ↦ θ y • uDotStar y) x)
    (hpGrad : DifferentiableAt ℝ (fun y ↦ θ y • gradient pNext y) x) :
    continuityResidual θ uDotNext x =
      continuityResidual θ uDotStar x - (Δt / ρ) * pressurePoissonLHS θ pNext x := by
  rw [continuityResidual_apply, continuityResidual_apply, pressurePoissonLHS_apply,
    fderivDivergence_apply, fderivDivergence_apply, fderivDivergence_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let pj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hu_j : DifferentiableAt ℝ (fun y ↦ (θ y • uDotStar y) j) x :=
    pj.differentiableAt.comp x huStar
  have hp_j : DifferentiableAt ℝ (fun y ↦ (θ y • gradient pNext y) j) x :=
    pj.differentiableAt.comp x hpGrad
  have hev : (fun y ↦ (θ y • uDotNext y) j) =ᶠ[𝓝 x]
      fun y ↦ (θ y • uDotStar y) j - (Δt / ρ) * (θ y • gradient pNext y) j := by
    filter_upwards [hU.mem_nhds hx] with y hy
    simpa only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using
      congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j) (hflux y hy)
  rw [hev.fderiv_eq]
  change fderiv ℝ ((fun y ↦ (θ y • uDotStar y) j) -
    fun y ↦ (Δt / ρ) * (θ y • gradient pNext y) j) x (EuclideanSpace.single j 1) = _
  rw [fderiv_sub hu_j (hp_j.const_mul (Δt / ρ)), fderiv_const_mul hp_j (Δt / ρ)]
  simp only [sub_apply, smul_apply, smul_eq_mul]

/-- Exact solenoidal projection equivalence under the neighborhood flux relation: for
$\rho \neq 0$ and $\Delta t \neq 0$, $\nabla \cdot (\theta \dot{\boldsymbol{u}}^{n+1})(x) = 0$
holds if and only if $\nabla \cdot (\theta \nabla p^{n+1})(x) = (\rho / \Delta t) \nabla \cdot
(\theta \dot{\boldsymbol{u}}^*)(x)$. -/
theorem continuityResidual_eq_zero_iff_pressurePoisson_of_flux_open
    {θ pNext : EuclideanSpace ℝ (Fin d) → ℝ} {ρ Δt : ℝ} (hρ : ρ ≠ 0) (hΔt : Δt ≠ 0)
    {uDotNext uDotStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {U : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hU : IsOpen U) (hx : x ∈ U)
    (hflux : ∀ y ∈ U,
      θ y • uDotNext y = θ y • uDotStar y - (Δt / ρ) • (θ y • gradient pNext y))
    (huStar : DifferentiableAt ℝ (fun y ↦ θ y • uDotStar y) x)
    (hpGrad : DifferentiableAt ℝ (fun y ↦ θ y • gradient pNext y) x) :
    continuityResidual θ uDotNext x = 0 ↔
      pressurePoissonLHS θ pNext x = pressurePoissonRHS ρ Δt θ uDotStar x := by
  rw [continuityResidual_corrector_eq hU hx hflux huStar hpGrad,
    pressurePoissonRHS_eq_mul_continuityResidual, sub_eq_zero]
  constructor <;> (intro h; rw [h]; field_simp [hρ, hΔt])

/-- Exact solenoidal projection equivalence from `fracStepCorrectorResidual = 0` on an open
neighborhood $U$ of $x$: for $\rho \neq 0$ and $\Delta t \neq 0$,
$\nabla \cdot (\theta \dot{\boldsymbol{u}}^{n+1})(x) = 0$ holds if and only if $p^{n+1}$ satisfies
the strong-form pressure Poisson equation at $x$. -/
theorem continuityResidual_eq_zero_iff_pressurePoisson
    {θ pNext : EuclideanSpace ℝ (Fin d) → ℝ} {ρ Δt : ℝ} (hρ : ρ ≠ 0) (hΔt : Δt ≠ 0)
    {uDotNext uDotStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {U : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hU : IsOpen U) (hx : x ∈ U)
    (hcorr : ∀ y ∈ U, fracStepCorrectorResidual θ ρ Δt uDotNext uDotStar pNext y = 0)
    (huStar : DifferentiableAt ℝ (fun y ↦ θ y • uDotStar y) x)
    (hpGrad : DifferentiableAt ℝ (fun y ↦ θ y • gradient pNext y) x) :
    continuityResidual θ uDotNext x = 0 ↔
      pressurePoissonLHS θ pNext x = pressurePoissonRHS ρ Δt θ uDotStar x := by
  exact continuityResidual_eq_zero_iff_pressurePoisson_of_flux_open hρ hΔt hU hx
    (fun y hy ↦ (fracStepCorrectorResidual_eq_zero_iff_flux hρ hΔt uDotNext uDotStar pNext y).mp
      (hcorr y hy)) huStar hpGrad

end StrongFormProjection

/-! ### Weak-Form Predictor–Corrector and Gauss–Green Derivation of the Weak PPE -/

section WeakFormGaussGreen

variable {d : ℕ}

/-- Weak-form Chorin predictor residual over $\Omega$ with deviatoric boundary traction
$\overline{\boldsymbol{t}}_s$ integrated against `D.boundaryMeasure` on $\Gamma_N$. -/
def weakPredictorResidual (Ω Γ_N : Set (EuclideanSpace ℝ (Fin d)))
    (D : GaussGreenBundle d) (θ : EuclideanSpace ℝ (Fin d) → ℝ) (ρ Δt : ℝ)
    (uDotStar uDotCurr bCurr : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (sCurr : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (A_tilde B_tilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (tBarS δu : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∫ x in Ω, ⟪(θ x * ρ / Δt) • (uDotStar x - uDotCurr x), δu x⟫_ℝ) -
    (-(∫ x in Ω, ⟪sCurr x, velGradMatrix δu x⟫_ℝ) + (∫ x in Ω, ⟪(θ x * ρ) • bCurr x, δu x⟫_ℝ) -
      (∫ x in Ω, ⟪(θ x * ρ * (A_tilde x + B_tilde x * ‖uDotCurr x‖)) • uDotCurr x, δu x⟫_ℝ) +
      (∫ x in Γ_N, ⟪tBarS x, δu x⟫_ℝ ∂D.boundaryMeasure))

theorem weakPredictorResidual_def
    (Ω Γ_N : Set (EuclideanSpace ℝ (Fin d))) (D : GaussGreenBundle d)
    (θ : EuclideanSpace ℝ (Fin d) → ℝ) (ρ Δt : ℝ)
    (uDotStar uDotCurr bCurr : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (sCurr : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (A_tilde B_tilde : EuclideanSpace ℝ (Fin d) → ℝ) :
    weakPredictorResidual Ω Γ_N D θ ρ Δt uDotStar uDotCurr bCurr sCurr A_tilde B_tilde =
      fun tBarS δu ↦ (∫ x in Ω, ⟪(θ x * ρ / Δt) • (uDotStar x - uDotCurr x), δu x⟫_ℝ) -
        (-(∫ x in Ω, ⟪sCurr x, velGradMatrix δu x⟫_ℝ) +
          (∫ x in Ω, ⟪(θ x * ρ) • bCurr x, δu x⟫_ℝ) -
          (∫ x in Ω, ⟪(θ x * ρ * (A_tilde x + B_tilde x * ‖uDotCurr x‖)) • uDotCurr x, δu x⟫_ℝ) +
          (∫ x in Γ_N, ⟪tBarS x, δu x⟫_ℝ ∂D.boundaryMeasure)) := by rfl

@[grind =] theorem weakPredictorResidual_apply
    (Ω Γ_N : Set (EuclideanSpace ℝ (Fin d))) (D : GaussGreenBundle d)
    (θ : EuclideanSpace ℝ (Fin d) → ℝ) (ρ Δt : ℝ)
    (uDotStar uDotCurr bCurr : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (sCurr : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (A_tilde B_tilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (tBarS δu : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    weakPredictorResidual Ω Γ_N D θ ρ Δt uDotStar uDotCurr bCurr sCurr A_tilde B_tilde tBarS δu =
      (∫ x in Ω, ⟪(θ x * ρ / Δt) • (uDotStar x - uDotCurr x), δu x⟫_ℝ) -
        (-(∫ x in Ω, ⟪sCurr x, velGradMatrix δu x⟫_ℝ) +
          (∫ x in Ω, ⟪(θ x * ρ) • bCurr x, δu x⟫_ℝ) -
          (∫ x in Ω, ⟪(θ x * ρ * (A_tilde x + B_tilde x * ‖uDotCurr x‖)) • uDotCurr x, δu x⟫_ℝ) +
          (∫ x in Γ_N, ⟪tBarS x, δu x⟫_ℝ ∂D.boundaryMeasure)) := by rfl

/-- Weak-form Chorin corrector residual
$\int_\Omega \langle (\theta \rho / \Delta t)(\dot{\boldsymbol{u}}^{n+1} -
\dot{\boldsymbol{u}}^*), \delta \boldsymbol{u} \rangle +
\int_\Omega \langle \theta \nabla p^{n+1}, \delta \boldsymbol{u} \rangle$. -/
def weakCorrectorResidual (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (θ : EuclideanSpace ℝ (Fin d) → ℝ) (ρ Δt : ℝ)
    (uDotNext uDotStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (pNext : EuclideanSpace ℝ (Fin d) → ℝ)
    (δu : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∫ x in Ω, ⟪(θ x * ρ / Δt) • (uDotNext x - uDotStar x), δu x⟫_ℝ) +
    (∫ x in Ω, ⟪θ x • gradient pNext x, δu x⟫_ℝ)

theorem weakCorrectorResidual_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (θ : EuclideanSpace ℝ (Fin d) → ℝ) (ρ Δt : ℝ)
    (uDotNext uDotStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (pNext : EuclideanSpace ℝ (Fin d) → ℝ) :
    weakCorrectorResidual Ω θ ρ Δt uDotNext uDotStar pNext = fun δu ↦
      (∫ x in Ω, ⟪(θ x * ρ / Δt) • (uDotNext x - uDotStar x), δu x⟫_ℝ) +
        (∫ x in Ω, ⟪θ x • gradient pNext x, δu x⟫_ℝ) := by rfl

@[grind =] theorem weakCorrectorResidual_apply (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (θ : EuclideanSpace ℝ (Fin d) → ℝ) (ρ Δt : ℝ)
    (uDotNext uDotStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (pNext : EuclideanSpace ℝ (Fin d) → ℝ)
    (δu : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    weakCorrectorResidual Ω θ ρ Δt uDotNext uDotStar pNext δu =
      (∫ x in Ω, ⟪(θ x * ρ / Δt) • (uDotNext x - uDotStar x), δu x⟫_ℝ) +
        (∫ x in Ω, ⟪θ x • gradient pNext x, δu x⟫_ℝ) := by rfl

/-- Weak-form pressure Poisson residual
$\int_\Omega \theta \langle \nabla p^{n+1}, \nabla \delta p \rangle -
(-\int_\Omega (\rho / \Delta t) \nabla \cdot (\theta \dot{\boldsymbol{u}}^*) \delta p +
\int_{\Gamma_N} \overline{t}_p \delta p)$. -/
def weakPressurePoissonResidual (Ω Γ_N : Set (EuclideanSpace ℝ (Fin d)))
    (D : GaussGreenBundle d) (θ : EuclideanSpace ℝ (Fin d) → ℝ) (ρ Δt : ℝ)
    (pNext : EuclideanSpace ℝ (Fin d) → ℝ)
    (uDotStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (tBarP δp : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∫ x in Ω, θ x * ⟪gradient pNext x, gradient δp x⟫_ℝ) -
    (-(∫ x in Ω, (ρ / Δt) * continuityResidual θ uDotStar x * δp x) +
      (∫ x in Γ_N, tBarP x * δp x ∂D.boundaryMeasure))

theorem weakPressurePoissonResidual_def (Ω Γ_N : Set (EuclideanSpace ℝ (Fin d)))
    (D : GaussGreenBundle d) (θ : EuclideanSpace ℝ (Fin d) → ℝ) (ρ Δt : ℝ)
    (pNext : EuclideanSpace ℝ (Fin d) → ℝ)
    (uDotStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    weakPressurePoissonResidual Ω Γ_N D θ ρ Δt pNext uDotStar = fun tBarP δp ↦
      (∫ x in Ω, θ x * ⟪gradient pNext x, gradient δp x⟫_ℝ) -
        (-(∫ x in Ω, (ρ / Δt) * continuityResidual θ uDotStar x * δp x) +
          (∫ x in Γ_N, tBarP x * δp x ∂D.boundaryMeasure)) := by rfl

@[grind =] theorem weakPressurePoissonResidual_apply (Ω Γ_N : Set (EuclideanSpace ℝ (Fin d)))
    (D : GaussGreenBundle d) (θ : EuclideanSpace ℝ (Fin d) → ℝ) (ρ Δt : ℝ)
    (pNext : EuclideanSpace ℝ (Fin d) → ℝ)
    (uDotStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (tBarP δp : EuclideanSpace ℝ (Fin d) → ℝ) :
    weakPressurePoissonResidual Ω Γ_N D θ ρ Δt pNext uDotStar tBarP δp =
      (∫ x in Ω, θ x * ⟪gradient pNext x, gradient δp x⟫_ℝ) -
        (-(∫ x in Ω, (ρ / Δt) * continuityResidual θ uDotStar x * δp x) +
          (∫ x in Γ_N, tBarP x * δp x ∂D.boundaryMeasure)) := by rfl

private lemma contDiff_one_gradient {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 2 φ) :
    ContDiff ℝ 1 (gradient φ) := by
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) := EuclideanSpace.equiv (Fin d) ℝ
  have heq : gradient φ =
      fun x ↦ e.symm fun i : Fin d ↦ fderiv ℝ φ x (EuclideanSpace.single i 1) := by
    ext x i; simp [e, gradient_euclidean_apply]
  rw [heq]
  exact e.symm.contDiff.comp (contDiff_pi.mpr fun i ↦
    (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)

private lemma continuous_continuityResidual {θ : EuclideanSpace ℝ (Fin d) → ℝ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hθ : ContDiff ℝ 1 θ) (hv : ContDiff ℝ 1 v) : Continuous (continuityResidual θ v) := by
  rw [continuityResidual_def, fderivDivergence_def]
  exact continuous_finsetSum _ fun j _ ↦
    (((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp (hθ.smul hv)).continuous_fderiv
      one_ne_zero).clm_apply continuous_const

/-- If the strong-form corrector equation holds on a measurable domain $\Omega$, then the weak
corrector residual vanishes for every integrable test pairing. -/
theorem weakCorrector_of_strong {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    {θ pNext : EuclideanSpace ℝ (Fin d) → ℝ} {ρ Δt : ℝ}
    {uDotNext uDotStar δu : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hcorr : ∀ x ∈ Ω, fracStepCorrectorResidual θ ρ Δt uDotNext uDotStar pNext x = 0)
    (hint₁ : IntegrableOn (fun x ↦ ⟪(θ x * ρ / Δt) • (uDotNext x - uDotStar x), δu x⟫_ℝ) Ω volume)
    (hint₂ : IntegrableOn (fun x ↦ ⟪θ x • gradient pNext x, δu x⟫_ℝ) Ω volume) :
    weakCorrectorResidual Ω θ ρ Δt uDotNext uDotStar pNext δu = 0 := by
  rw [weakCorrectorResidual_apply, ← integral_add hint₁ hint₂]
  have hzero : ∫ x in Ω, (⟪(θ x * ρ / Δt) • (uDotNext x - uDotStar x), δu x⟫_ℝ +
      ⟪θ x • gradient pNext x, δu x⟫_ℝ) = ∫ _ in Ω, (0 : ℝ) :=
    setIntegral_congr_fun hΩ fun x hx ↦ by
      have hx0 : (θ x * ρ / Δt) • (uDotNext x - uDotStar x) + θ x • gradient pNext x = 0 := by
        simpa only [fracStepCorrectorResidual_def] using hcorr x hx
      rw [← inner_add_left, hx0, inner_zero_left]
  rw [hzero, integral_zero]

/-- Gauss–Green derivation of the weak predictor equation on any `IsGaussGreenBoundaryDomain` with
mixed Dirichlet/Neumann boundary partition $\partial\Omega = \Gamma_D \cup \Gamma_N$: under
$\delta\boldsymbol{u} = 0$ on $\Gamma_D$ and prescribed deviatoric traction
$\overline{\boldsymbol{t}}_s = \boldsymbol{s}^n \cdot \boldsymbol{n}$ on $\Gamma_N$,
`weakPredictorResidual = 0`. -/
theorem weakPredictor_of_strong {Ω Γ_D Γ_N : Set (EuclideanSpace ℝ (Fin d))}
    {D : GaussGreenBundle d} (hGG : IsGaussGreenBoundaryDomain Ω D) (hΩ : MeasurableSet Ω)
    (hpart : frontier Ω = Γ_D ∪ Γ_N) (hdisj : Disjoint Γ_D Γ_N) (hΓN : MeasurableSet Γ_N)
    {θ A_tilde B_tilde : EuclideanSpace ℝ (Fin d) → ℝ} {ρ Δt : ℝ}
    {uDotStar uDotCurr bCurr tBarS δu : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {sCurr : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hs : ∀ i j, ContDiff ℝ 1 (fun y ↦ sCurr y i j)) (hδu : ContDiff ℝ 1 δu)
    (hpred : ∀ x ∈ Ω,
      fracStepPredictorResidual θ ρ Δt uDotStar uDotCurr bCurr sCurr A_tilde B_tilde x = 0)
    (hBC_D : ∀ x ∈ Γ_D, δu x = 0)
    (htBarS : ∀ x ∈ Γ_N, tBarS x = WithLp.toLp 2 ((sCurr x).mulVec (D.outwardNormal x)))
    (hintBody : IntegrableOn (fun x ↦ ⟪(θ x * ρ) • bCurr x, δu x⟫_ℝ) Ω volume)
    (hintDrag : IntegrableOn (fun x ↦
      ⟪(θ x * ρ * (A_tilde x + B_tilde x * ‖uDotCurr x‖)) • uDotCurr x, δu x⟫_ℝ) Ω volume)
    (hintStress : IntegrableOn (fun x ↦ ⟪sCurr x, velGradMatrix δu x⟫_ℝ) Ω volume) :
    weakPredictorResidual Ω Γ_N D θ ρ Δt uDotStar uDotCurr bCurr sCurr A_tilde B_tilde tBarS δu =
      0 := by
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) := EuclideanSpace.equiv (Fin d) ℝ
  let G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ e.symm fun j : Fin d ↦ ∑ i : Fin d, sCurr y i j * δu y i
  have hδu_c1 : ∀ i : Fin d, ContDiff ℝ 1 (fun y ↦ δu y i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hδu
  have hG : ContDiff ℝ 1 G :=
    e.symm.contDiff.comp (contDiff_pi.mpr fun j ↦ ContDiff.sum fun i _ ↦ (hs i j).mul (hδu_c1 i))
  obtain ⟨hintDivG, hI_bdry, hGG_eq⟩ :=
    (isGaussGreenBoundaryDomain_iff.mp hGG).2.2.2.2.2.2.2 G hG
  have hdivG : ∀ x : EuclideanSpace ℝ (Fin d), fderivDivergence G x =
      ⟪tensorDiv sCurr x, δu x⟫_ℝ + ⟪sCurr x, velGradMatrix δu x⟫_ℝ := fun x ↦ by
    rw [fderivDivergence_apply, PiLp.inner_apply, Matrix.frobenius_real_inner_eq_sum_mul]
    have hsum_j : ∀ j : Fin d, fderiv ℝ (fun y ↦ G y j) x (EuclideanSpace.single j 1) =
        ∑ i : Fin d, (fderiv ℝ (fun y ↦ sCurr y i j) x (EuclideanSpace.single j 1) * δu x i +
          sCurr x i j * fderiv ℝ (fun y ↦ δu y i) x (EuclideanSpace.single j 1)) := fun j ↦ by
      have hdiff_i : ∀ i ∈ (Finset.univ : Finset (Fin d)),
          DifferentiableAt ℝ (fun y ↦ sCurr y i j * δu y i) x := fun i _ ↦
        ((hs i j).differentiable one_ne_zero x).mul ((hδu_c1 i).differentiable one_ne_zero x)
      change fderiv ℝ (fun y ↦ ∑ i : Fin d, sCurr y i j * δu y i) x
        (EuclideanSpace.single j 1) = _
      rw [fderiv_fun_sum hdiff_i, sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change fderiv ℝ ((fun y ↦ sCurr y i j) * fun y ↦ δu y i) x (EuclideanSpace.single j 1) = _
      rw [fderiv_mul ((hs i j).differentiable one_ne_zero x)
        ((hδu_c1 i).differentiable one_ne_zero x)]
      simp only [add_apply, smul_apply, smul_eq_mul]; ring
    simp_rw [hsum_j]; rw [Finset.sum_comm]; simp_rw [Finset.sum_add_distrib]; congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, tensorDiv_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [velGradMatrix_apply]
  have hintTensorDiv : IntegrableOn (fun x ↦ ⟪tensorDiv sCurr x, δu x⟫_ℝ) Ω volume :=
    (hintDivG.sub hintStress).congr_fun
      (fun x _ ↦ by simp only [Pi.sub_apply, hdivG x]; ring) hΩ
  have hbd_eq : ∫ x in frontier Ω, ⟪G x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure =
      ∫ x in Γ_N, ⟪tBarS x, δu x⟫_ℝ ∂D.boundaryMeasure := by
    rw [hpart] at hI_bdry ⊢
    rw [setIntegral_union hdisj hΓN (hI_bdry.mono_set subset_union_left)
      (hI_bdry.mono_set subset_union_right)]
    have hD_zero : (∫ x in Γ_D, ⟪G x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        have hGx : G x = 0 := by
          ext j; change (∑ i : Fin d, sCurr x i j * δu x i) = 0; simp [hBC_D x hx]
        rw [hGx, inner_zero_left]
    rw [hD_zero, zero_add]
    refine setIntegral_congr_fun hΓN fun x hx ↦ ?_
    have hGx : ∀ j : Fin d, G x j = ∑ i : Fin d, sCurr x i j * δu x i := fun _ ↦ rfl
    rw [htBarS x hx, PiLp.inner_apply, PiLp.inner_apply]
    simp only [hGx, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct]
    have h1 : (∑ j : Fin d, D.outwardNormal x j * ∑ i : Fin d, sCurr x i j * δu x i) =
        ∑ j : Fin d, ∑ i : Fin d, D.outwardNormal x j * (sCurr x i j * δu x i) :=
      Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (∑ j : Fin d, D.outwardNormal x j * (sCurr x i j * δu x i)) =
      δu x i * ∑ j : Fin d, sCurr x i j * D.outwardNormal x j
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hvol_G : ∫ x in Ω, fderivDivergence G x =
      (∫ x in Ω, ⟪tensorDiv sCurr x, δu x⟫_ℝ) + (∫ x in Ω, ⟪sCurr x, velGradMatrix δu x⟫_ℝ) := by
    simp_rw [hdivG]; exact integral_add hintTensorDiv hintStress
  have hcongr : ∫ x in Ω, ⟪(θ x * ρ / Δt) • (uDotStar x - uDotCurr x), δu x⟫_ℝ =
      ∫ x in Ω, (⟪tensorDiv sCurr x, δu x⟫_ℝ + ⟪(θ x * ρ) • bCurr x, δu x⟫_ℝ -
        ⟪(θ x * ρ * (A_tilde x + B_tilde x * ‖uDotCurr x‖)) • uDotCurr x, δu x⟫_ℝ) := by
    refine setIntegral_congr_fun hΩ fun x hx ↦ ?_
    have heq : (θ x * ρ / Δt) • (uDotStar x - uDotCurr x) = tensorDiv sCurr x +
        (θ x * ρ) • bCurr x -
          (θ x * ρ * (A_tilde x + B_tilde x * ‖uDotCurr x‖)) • uDotCurr x := by
      ext i
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) (hpred x hx)
      simp only [fracStepPredictorResidual_apply, PiLp.zero_apply] at hi
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith
    rw [heq, inner_sub_left, inner_add_left]
  have hsub1 := integral_sub (μ := volume.restrict Ω) (hintTensorDiv.add hintBody) hintDrag
  have hadd1 := integral_add (μ := volume.restrict Ω) hintTensorDiv hintBody
  dsimp only [Pi.sub_apply, Pi.add_apply] at hsub1 hadd1
  rw [weakPredictorResidual_apply]
  linarith [hcongr, hsub1, hadd1, hGG_eq, hvol_G, hbd_eq]

/-- Gauss–Green derivation of the weak pressure Poisson equation on any
`IsGaussGreenBoundaryDomain` $\Omega$ with mixed Dirichlet/Neumann boundary partition
$\partial\Omega = \Gamma_D \cup \Gamma_N$: if $\delta p = 0$ on $\Gamma_D$ (free-surface pressure
pinning) and $\langle \theta \nabla p^{n+1}, \boldsymbol{n} \rangle = \overline{t}_p$ on
$\Gamma_N$, then $\int_\Omega \theta \langle \nabla p^{n+1}, \nabla \delta p \rangle =
-\int_\Omega (\rho / \Delta t) \nabla \cdot (\theta \dot{\boldsymbol{u}}^*) \delta p +
\int_{\Gamma_N} \overline{t}_p \delta p$. -/
theorem weakPressurePoisson_of_strong {Ω Γ_D Γ_N : Set (EuclideanSpace ℝ (Fin d))}
    {D : GaussGreenBundle d} (hGG : IsGaussGreenBoundaryDomain Ω D) (hΩ : MeasurableSet Ω)
    (hpart : frontier Ω = Γ_D ∪ Γ_N) (hdisj : Disjoint Γ_D Γ_N) (hΓN : MeasurableSet Γ_N)
    {θ pNext δp tBarP : EuclideanSpace ℝ (Fin d) → ℝ} {ρ Δt : ℝ}
    {uDotStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hθ : ContDiff ℝ 1 θ) (hp : ContDiff ℝ 2 pNext) (hδp : ContDiff ℝ 1 δp)
    (hppe : ∀ x ∈ Ω, pressurePoissonLHS θ pNext x = pressurePoissonRHS ρ Δt θ uDotStar x)
    (hBC_D : ∀ x ∈ Γ_D, δp x = 0)
    (htBarP : ∀ x ∈ Γ_N, ⟪θ x • gradient pNext x, D.outwardNormal x⟫_ℝ = tBarP x)
    (hintRHS : IntegrableOn
      (fun x ↦ (ρ / Δt) * continuityResidual θ uDotStar x * δp x) Ω volume) :
    ∫ x in Ω, θ x * ⟪gradient pNext x, gradient δp x⟫_ℝ =
      -(∫ x in Ω, (ρ / Δt) * continuityResidual θ uDotStar x * δp x) +
        ∫ x in Γ_N, tBarP x * δp x ∂D.boundaryMeasure := by
  have hflux_c1 : ContDiff ℝ 1 (fun y ↦ θ y • gradient pNext y) :=
    hθ.smul (contDiff_one_gradient hp)
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ δp y • (θ y • gradient pNext y)
  obtain ⟨hintDivF, hI_bdry, hGG_eq⟩ :=
    (isGaussGreenBoundaryDomain_iff.mp hGG).2.2.2.2.2.2.2 F (hδp.smul hflux_c1)
  have hdivF_on : ∀ x ∈ Ω, fderivDivergence F x =
      (ρ / Δt) * continuityResidual θ uDotStar x * δp x +
        θ x * ⟪gradient pNext x, gradient δp x⟫_ℝ := fun x hx ↦ by
    have h1 := fderivDivergence_smul_eq (hδp.differentiable one_ne_zero x)
      (hflux_c1.differentiable one_ne_zero x)
    dsimp only [F]
    rw [h1, ← pressurePoissonLHS_apply, hppe x hx, pressurePoissonRHS_eq_mul_continuityResidual,
      real_inner_smul_left]; ring
  have hintLHS : IntegrableOn (fun x ↦ θ x * ⟪gradient pNext x, gradient δp x⟫_ℝ) Ω volume :=
    (hintDivF.sub hintRHS).congr_fun
      (fun x hx ↦ by simp only [Pi.sub_apply, hdivF_on x hx]; ring) hΩ
  have hvol_eq : ∫ x in Ω, fderivDivergence F x =
      (∫ x in Ω, (ρ / Δt) * continuityResidual θ uDotStar x * δp x) +
        (∫ x in Ω, θ x * ⟪gradient pNext x, gradient δp x⟫_ℝ) := by
    rw [setIntegral_congr_fun hΩ hdivF_on, integral_add hintRHS hintLHS]
  have hbd_eq : ∫ x in frontier Ω, ⟪F x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure =
      ∫ x in Γ_N, tBarP x * δp x ∂D.boundaryMeasure := by
    rw [hpart] at hI_bdry ⊢
    rw [setIntegral_union hdisj hΓN (hI_bdry.mono_set subset_union_left)
      (hI_bdry.mono_set subset_union_right)]
    have hD_zero : (∫ x in Γ_D, ⟪F x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [F, hBC_D x hx]
    rw [hD_zero, zero_add]
    refine setIntegral_congr_fun hΓN fun x hx ↦ ?_
    dsimp only [F]; rw [real_inner_smul_left, htBarP x hx, mul_comm]
  linarith [hGG_eq, hvol_eq, hbd_eq]

/-- Bounded-domain specialization of `weakPressurePoisson_of_strong`: on any bounded measurable
`IsGaussGreenBoundaryDomain` $\Omega$ with $\dot{\boldsymbol{u}}^* \in C^1$, volume integrability
is discharged automatically by compactness of $\overline{\Omega}$. -/
theorem weakPressurePoisson_of_bounded {Ω Γ_D Γ_N : Set (EuclideanSpace ℝ (Fin d))}
    {D : GaussGreenBundle d} (hGG : IsGaussGreenBoundaryDomain Ω D)
    (hΩ : MeasurableSet Ω) (hbdd : Bornology.IsBounded Ω)
    (hpart : frontier Ω = Γ_D ∪ Γ_N) (hdisj : Disjoint Γ_D Γ_N) (hΓN : MeasurableSet Γ_N)
    {θ pNext δp tBarP : EuclideanSpace ℝ (Fin d) → ℝ} {ρ Δt : ℝ}
    {uDotStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hθ : ContDiff ℝ 1 θ) (hp : ContDiff ℝ 2 pNext)
    (hu : ContDiff ℝ 1 uDotStar) (hδp : ContDiff ℝ 1 δp)
    (hppe : ∀ x ∈ Ω, pressurePoissonLHS θ pNext x = pressurePoissonRHS ρ Δt θ uDotStar x)
    (hBC_D : ∀ x ∈ Γ_D, δp x = 0)
    (htBarP : ∀ x ∈ Γ_N, ⟪θ x • gradient pNext x, D.outwardNormal x⟫_ℝ = tBarP x) :
    ∫ x in Ω, θ x * ⟪gradient pNext x, gradient δp x⟫_ℝ =
      -(∫ x in Ω, (ρ / Δt) * continuityResidual θ uDotStar x * δp x) +
        ∫ x in Γ_N, tBarP x * δp x ∂D.boundaryMeasure := by
  have hcont : Continuous (fun x ↦ (ρ / Δt) * continuityResidual θ uDotStar x * δp x) :=
    (continuous_const.mul (continuous_continuityResidual hθ hu)).mul hδp.continuous
  exact weakPressurePoisson_of_strong hGG hΩ hpart hdisj hΓN hθ hp hδp hppe hBC_D htBarP
    ((hcont.continuousOn.integrableOn_compact hbdd.isCompact_closure).mono_set subset_closure)

/-- End-to-end solenoidal corrector to weak PPE theorem: on any bounded open
`IsGaussGreenBoundaryDomain` $\Omega$ with mixed boundary partition
$\partial\Omega = \Gamma_D \cup \Gamma_N$, $\rho \neq 0$, and $\Delta t \neq 0$, if the strong
corrector holds on $\Omega$ and $\nabla \cdot (\theta \dot{\boldsymbol{u}}^{n+1}) = 0$ on
$\Omega$, then `weakPressurePoissonResidual` vanishes for every $C^1$ test pressure $\delta p$
vanishing on $\Gamma_D$. -/
theorem weakPressurePoisson_of_solenoidal_corrector {Ω Γ_D Γ_N : Set (EuclideanSpace ℝ (Fin d))}
    {D : GaussGreenBundle d} (hGG : IsGaussGreenBoundaryDomain Ω D)
    (hOpen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hpart : frontier Ω = Γ_D ∪ Γ_N) (hdisj : Disjoint Γ_D Γ_N) (hΓN : MeasurableSet Γ_N)
    {θ pNext δp tBarP : EuclideanSpace ℝ (Fin d) → ℝ} {ρ Δt : ℝ} (hρ : ρ ≠ 0) (hΔt : Δt ≠ 0)
    {uDotNext uDotStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hθ : ContDiff ℝ 1 θ) (hp : ContDiff ℝ 2 pNext)
    (hu : ContDiff ℝ 1 uDotStar) (hδp : ContDiff ℝ 1 δp)
    (hcorr : ∀ x ∈ Ω, fracStepCorrectorResidual θ ρ Δt uDotNext uDotStar pNext x = 0)
    (hsol : ∀ x ∈ Ω, continuityResidual θ uDotNext x = 0)
    (hBC_D : ∀ x ∈ Γ_D, δp x = 0)
    (htBarP : ∀ x ∈ Γ_N, ⟪θ x • gradient pNext x, D.outwardNormal x⟫_ℝ = tBarP x) :
    weakPressurePoissonResidual Ω Γ_N D θ ρ Δt pNext uDotStar tBarP δp = 0 := by
  have hu_diff := (hθ.smul hu).differentiable one_ne_zero
  have hp_diff := (hθ.smul (contDiff_one_gradient hp)).differentiable one_ne_zero
  have hppe : ∀ x ∈ Ω, pressurePoissonLHS θ pNext x = pressurePoissonRHS ρ Δt θ uDotStar x :=
    fun x hx ↦ (continuityResidual_eq_zero_iff_pressurePoisson hρ hΔt hOpen hx hcorr
      (hu_diff x) (hp_diff x)).mp (hsol x hx)
  rw [weakPressurePoissonResidual_apply,
    weakPressurePoisson_of_bounded hGG hOpen.measurableSet hbdd hpart hdisj hΓN hθ hp hu hδp
      hppe hBC_D htBarP, sub_self]

/-- Concrete three-dimensional weak pressure Poisson theorem on open Euclidean balls
$B(x_0, R) \subset \mathbb{R}^3$ ($R > 0$) equipped with `ballGaussGreenBundle3` under a mixed
Dirichlet/Neumann boundary partition $\partial B(x_0, R) = \Gamma_D \cup \Gamma_N$. -/
theorem weakPressurePoisson_ball3 (x₀ : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 < R)
    {Γ_D Γ_N : Set (EuclideanSpace ℝ (Fin 3))} (hpart : frontier (ball x₀ R) = Γ_D ∪ Γ_N)
    (hdisj : Disjoint Γ_D Γ_N) (hΓN : MeasurableSet Γ_N)
    {θ pNext δp tBarP : EuclideanSpace ℝ (Fin 3) → ℝ} {ρ Δt : ℝ}
    {uDotStar : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hθ : ContDiff ℝ 1 θ) (hp : ContDiff ℝ 2 pNext)
    (hu : ContDiff ℝ 1 uDotStar) (hδp : ContDiff ℝ 1 δp)
    (hppe : ∀ x ∈ ball x₀ R, pressurePoissonLHS θ pNext x = pressurePoissonRHS ρ Δt θ uDotStar x)
    (hBC_D : ∀ x ∈ Γ_D, δp x = 0)
    (htBarP : ∀ x ∈ Γ_N, ⟪θ x • gradient pNext x, ‖x - x₀‖⁻¹ • (x - x₀)⟫_ℝ = tBarP x) :
    ∫ x in ball x₀ R, θ x * ⟪gradient pNext x, gradient δp x⟫_ℝ =
      -(∫ x in ball x₀ R, (ρ / Δt) * continuityResidual θ uDotStar x * δp x) +
        ∫ x in Γ_N, tBarP x * δp x ∂(ballGaussGreenBundle3 x₀ R).boundaryMeasure := by
  refine weakPressurePoisson_of_bounded (isGaussGreenBoundaryDomain_ball3 x₀ hR)
    measurableSet_ball isBounded_ball hpart hdisj hΓN hθ hp hu hδp hppe hBC_D fun x hx ↦ ?_
  rw [ballGaussGreenBundle3_outwardNormal]; exact htBarP x hx

/-- Concrete 3D Euclidean ball mixed-hemisphere non-vacuity witness on $B(x_0, R)$ ($R > 0$):
partitioning $\partial B(x_0, R)$ into the upper free-surface Dirichlet hemisphere
$\Gamma_D = \{x \in \partial B(x_0, R) \mid (x_0)_2 \le x_2\}$ and lower Neumann hemisphere
$\Gamma_N = \{x \in \partial B(x_0, R) \mid x_2 < (x_0)_2\}$ yields nonempty disjoint measurable
pieces and a smooth scalar test pressure $\delta p \in C^1(\mathbb{R}^3, \mathbb{R})$ vanishing on
$\Gamma_D$, nonzero on both $B(x_0, R)$ and $\Gamma_N$, and satisfying
`weakPressurePoissonResidual = 0` for any $C^1$ porosity $\theta$ under hydrostatic Chorin
projection ($\dot{\boldsymbol{u}}^* = \Delta t \, \boldsymbol{b}_0$,
$p^{n+1}(x) = \rho \langle \boldsymbol{b}_0, x - x_0 \rangle$). -/
theorem weakPressurePoisson_ball3_mixed_witness
    (x₀ b₀ : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 < R)
    {θ : EuclideanSpace ℝ (Fin 3) → ℝ} (hθ : ContDiff ℝ 1 θ)
    {ρ Δt : ℝ} (hρ : ρ ≠ 0) (hΔt : Δt ≠ 0) :
    let Γ_D : Set (EuclideanSpace ℝ (Fin 3)) := {x ∈ frontier (ball x₀ R) | x₀ 2 ≤ x 2}
    let Γ_N : Set (EuclideanSpace ℝ (Fin 3)) := {x ∈ frontier (ball x₀ R) | x 2 < x₀ 2}
    let D := ballGaussGreenBundle3 x₀ R
    let pNext : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ ρ * ⟪b₀, x - x₀⟫_ℝ
    let tBarP : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun x ↦ ⟪θ x • gradient pNext x, D.outwardNormal x⟫_ℝ
    Γ_D.Nonempty ∧ Γ_N.Nonempty ∧ frontier (ball x₀ R) = Γ_D ∪ Γ_N ∧ Disjoint Γ_D Γ_N ∧
      MeasurableSet Γ_D ∧ MeasurableSet Γ_N ∧
      ∃ δp : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ 1 δp ∧ (∀ x ∈ Γ_D, δp x = 0) ∧
        (∃ x ∈ ball x₀ R, δp x ≠ 0) ∧ (∃ y ∈ Γ_N, δp y ≠ 0) ∧
        weakPressurePoissonResidual (ball x₀ R) Γ_N D θ ρ Δt pNext (fun _ ↦ Δt • b₀)
          tBarP δp = 0 := by
  intro Γ_D Γ_N D pNext tBarP
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have he₂ : ‖e₂‖ = 1 := by simp [e₂, PiLp.norm_single]
  have hfr : frontier (ball x₀ R) = sphere x₀ R := frontier_ball x₀ hR.ne'
  have hnorth : x₀ + R • e₂ ∈ Γ_D := ⟨by rw [hfr, mem_sphere, dist_self_add_left, norm_smul,
    he₂, mul_one, Real.norm_of_nonneg hR.le], by simp [e₂, hR.le]⟩
  let c : EuclideanSpace ℝ (Fin 3) := x₀ - R • e₂
  have hsouth : c ∈ Γ_N := ⟨by rw [hfr, mem_sphere, dist_eq_norm, sub_sub_cancel_left, norm_neg,
    norm_smul, he₂, mul_one, Real.norm_of_nonneg hR.le], by simp [c, e₂, hR]⟩
  have hpart : frontier (ball x₀ R) = Γ_D ∪ Γ_N := Set.ext fun x ↦
    ⟨fun hx ↦ (le_or_gt (x₀ 2) (x 2)).imp (⟨hx, ·⟩) (⟨hx, ·⟩), fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint Γ_D Γ_N := disjoint_left.mpr fun _ h₁ h₂ ↦ not_lt_of_ge h₁.2 h₂.2
  let p₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 2
  have hΓD : MeasurableSet Γ_D := isClosed_frontier.measurableSet.inter
    (measurableSet_le measurable_const p₂.continuous.measurable)
  have hΓN : MeasurableSet Γ_N := isClosed_frontier.measurableSet.inter
    (measurableSet_lt p₂.continuous.measurable measurable_const)
  let bump : ContDiffBump c := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  let δp : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ bump x
  have hδp_cd : ContDiff ℝ 1 δp := bump.contDiff.of_le (mod_cast le_top)
  have hBC_D : ∀ x ∈ Γ_D, δp x = 0 := fun x hx ↦ bump.zero_of_le_dist <| by
    have hc2 : c 2 = x₀ 2 - R := by simp [c, e₂]
    have hcoord : R ≤ |x 2 - c 2| := by
      rw [hc2, abs_of_nonneg (by linarith [hx.2])]; linarith [hx.2]
    exact hcoord.trans (PiLp.norm_apply_le (x - c) 2)
  let x_in : EuclideanSpace ℝ (Fin 3) := x₀ - (3 * R / 4) • e₂
  have hx_in : x_in ∈ ball x₀ R := by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, he₂, mul_one,
      Real.norm_of_nonneg (by positivity)]; linarith
  have hδp_in : δp x_in ≠ 0 := (bump.pos_of_mem_ball (by
    have hsub : x_in - c = (R / 4) • e₂ := by
      ext i; simp only [x_in, c, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [mem_ball, dist_eq_norm, hsub, norm_smul, he₂, mul_one,
      Real.norm_of_nonneg (by positivity)]; linarith)).ne'
  have hδp_south : δp c ≠ 0 := by
    rw [show δp c = 1 from bump.one_of_mem_closedBall (mem_closedBall_self (half_pos hR).le)]
    exact one_ne_zero
  have hp_cd : ContDiff ℝ 2 pNext :=
    contDiff_const.mul ((innerSL ℝ b₀).contDiff.comp (contDiff_id.sub contDiff_const))
  have hgrad_p : ∀ x, gradient pNext x = ρ • b₀ := fun x ↦ by
    ext i
    have hf : HasFDerivAt pNext (ρ • ((innerSL ℝ b₀).comp (ContinuousLinearMap.id ℝ _ - 0))) x :=
      (((innerSL ℝ b₀).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub (hasFDerivAt_const x₀ x))).const_mul ρ)
    rw [gradient_euclidean_apply, hf.fderiv]; simp [PiLp.inner_apply]
  have hcorr : ∀ x ∈ ball x₀ R,
      fracStepCorrectorResidual θ ρ Δt (fun _ ↦ 0) (fun _ ↦ Δt • b₀) pNext x = 0 := fun x _ ↦ by
    ext i; simp only [fracStepCorrectorResidual_apply, hgrad_p x, PiLp.zero_apply,
      PiLp.smul_apply, smul_eq_mul]; field_simp [hΔt]; ring
  exact ⟨⟨_, hnorth⟩, ⟨c, hsouth⟩, hpart, hdisj, hΓD, hΓN, δp, hδp_cd, hBC_D,
    ⟨x_in, hx_in, hδp_in⟩, ⟨c, hsouth, hδp_south⟩,
    weakPressurePoisson_of_solenoidal_corrector (isGaussGreenBoundaryDomain_ball3 x₀ hR)
      isOpen_ball isBounded_ball hpart hdisj hΓN hρ hΔt hθ hp_cd contDiff_const hδp_cd hcorr
      (fun x _ ↦ continuityResidual_zero_right θ x) hBC_D (fun _ _ ↦ rfl)⟩

end WeakFormGaussGreen

/-! ### Fully Discrete MPM Predictor–PPE–Corrector Operators and Matrix Properties -/

section DiscreteMPM

/-- Nodal internal deviatoric force
$\boldsymbol{f}_I^{\mathrm{int}} = -\sum_p \boldsymbol{B}_{Ip}^{\mathsf{T}} \boldsymbol{s}_p^n
V_p^n$ assembled from strain–displacement matrices
$\boldsymbol{B}_{Ip} \in \mathbb{R}^{m \times d}$ and particle shear-stress vectors
$\boldsymbol{s}_p^n \in \mathbb{R}^m$. -/
def mpmInternalForce {nNodes nParticles m d : ℕ}
    (B : Fin nNodes → Fin nParticles → Matrix (Fin m) (Fin d) ℝ)
    (sVoigt : Fin nParticles → Fin m → ℝ) (V : Fin nParticles → ℝ)
    (I : Fin nNodes) : EuclideanSpace ℝ (Fin d) :=
  -∑ p : Fin nParticles, V p • WithLp.toLp 2 ((B I p).transpose.mulVec (sVoigt p))

theorem mpmInternalForce_def {nNodes nParticles m d : ℕ}
    (B : Fin nNodes → Fin nParticles → Matrix (Fin m) (Fin d) ℝ)
    (sVoigt : Fin nParticles → Fin m → ℝ) (V : Fin nParticles → ℝ) :
    mpmInternalForce B sVoigt V = fun I ↦
      -∑ p : Fin nParticles, V p • WithLp.toLp 2 ((B I p).transpose.mulVec (sVoigt p)) := by rfl

@[simp, grind =] theorem mpmInternalForce_apply {nNodes nParticles m d : ℕ}
    (B : Fin nNodes → Fin nParticles → Matrix (Fin m) (Fin d) ℝ)
    (sVoigt : Fin nParticles → Fin m → ℝ) (V : Fin nParticles → ℝ)
    (I : Fin nNodes) (i : Fin d) :
    mpmInternalForce B sVoigt V I i =
      -∑ p : Fin nParticles, V p * ((B I p).transpose.mulVec (sVoigt p) i) := by
  dsimp only [mpmInternalForce]; rw [PiLp.neg_apply, euclidean_sum_apply]; simp

/-- Nodal external body force
$\boldsymbol{f}_I^{\mathrm{ext}} = \sum_p m_p S_{Ip} \boldsymbol{b}_p^n$. -/
def mpmExternalForce {nNodes nParticles d : ℕ} (m : Fin nParticles → ℝ)
    (S : Fin nNodes → Fin nParticles → ℝ) (b : Fin nParticles → EuclideanSpace ℝ (Fin d))
    (I : Fin nNodes) : EuclideanSpace ℝ (Fin d) :=
  ∑ p : Fin nParticles, (m p * S I p) • b p

theorem mpmExternalForce_def {nNodes nParticles d : ℕ} (m : Fin nParticles → ℝ)
    (S : Fin nNodes → Fin nParticles → ℝ) (b : Fin nParticles → EuclideanSpace ℝ (Fin d)) :
    mpmExternalForce m S b = fun I ↦ ∑ p : Fin nParticles, (m p * S I p) • b p := by rfl

@[simp, grind =] theorem mpmExternalForce_apply {nNodes nParticles d : ℕ}
    (m : Fin nParticles → ℝ) (S : Fin nNodes → Fin nParticles → ℝ)
    (b : Fin nParticles → EuclideanSpace ℝ (Fin d)) (I : Fin nNodes) (i : Fin d) :
    mpmExternalForce m S b I i = ∑ p : Fin nParticles, m p * S I p * b p i := by
  dsimp only [mpmExternalForce]; rw [euclidean_sum_apply]; simp [mul_assoc]

/-- Nodal explicit Darcy–Forchheimer drag force
$\boldsymbol{f}_I^{\mathrm{drag}} = -\left(\sum_p \theta_p^n \rho_p
(\widetilde{A}_p + \widetilde{B}_p \|\dot{\boldsymbol{u}}_p^n\|) S_{Ip} V_p^n\right)
\dot{\boldsymbol{u}}_I^n$. -/
def mpmDragForce {nNodes nParticles d : ℕ} (θ ρ A_tilde B_tilde : Fin nParticles → ℝ)
    (uDotParticle : Fin nParticles → EuclideanSpace ℝ (Fin d))
    (S : Fin nNodes → Fin nParticles → ℝ) (V : Fin nParticles → ℝ)
    (uDotNode : Fin nNodes → EuclideanSpace ℝ (Fin d)) (I : Fin nNodes) :
    EuclideanSpace ℝ (Fin d) :=
  -(∑ p : Fin nParticles,
      θ p * ρ p * (A_tilde p + B_tilde p * ‖uDotParticle p‖) * S I p * V p) • uDotNode I

theorem mpmDragForce_def {nNodes nParticles d : ℕ} (θ ρ A_tilde B_tilde : Fin nParticles → ℝ)
    (uDotParticle : Fin nParticles → EuclideanSpace ℝ (Fin d))
    (S : Fin nNodes → Fin nParticles → ℝ) (V : Fin nParticles → ℝ)
    (uDotNode : Fin nNodes → EuclideanSpace ℝ (Fin d)) :
    mpmDragForce θ ρ A_tilde B_tilde uDotParticle S V uDotNode = fun I ↦ -(∑ p : Fin nParticles,
      θ p * ρ p * (A_tilde p + B_tilde p * ‖uDotParticle p‖) * S I p * V p) • uDotNode I := by rfl

@[simp, grind =] theorem mpmDragForce_apply {nNodes nParticles d : ℕ}
    (θ ρ A_tilde B_tilde : Fin nParticles → ℝ)
    (uDotParticle : Fin nParticles → EuclideanSpace ℝ (Fin d))
    (S : Fin nNodes → Fin nParticles → ℝ) (V : Fin nParticles → ℝ)
    (uDotNode : Fin nNodes → EuclideanSpace ℝ (Fin d)) (I : Fin nNodes) (i : Fin d) :
    mpmDragForce θ ρ A_tilde B_tilde uDotParticle S V uDotNode I i = -(∑ p : Fin nParticles,
      θ p * ρ p * (A_tilde p + B_tilde p * ‖uDotParticle p‖) * S I p * V p) * uDotNode I i := by
  simp [mpmDragForce_def]

/-- Nodal intermediate predictor acceleration
$\ddot{\boldsymbol{u}}_I^* = (1 / m_I^n)(\boldsymbol{f}_I^{\mathrm{int}} +
\boldsymbol{f}_I^{\mathrm{ext}} + \boldsymbol{f}_I^{\mathrm{drag}})$. -/
def mpmPredictorAcc {nNodes d : ℕ} (mNode : Fin nNodes → ℝ)
    (fInt fExt fDrag : Fin nNodes → EuclideanSpace ℝ (Fin d))
    (I : Fin nNodes) : EuclideanSpace ℝ (Fin d) :=
  (1 / mNode I) • (fInt I + fExt I + fDrag I)

theorem mpmPredictorAcc_def {nNodes d : ℕ} (mNode : Fin nNodes → ℝ)
    (fInt fExt fDrag : Fin nNodes → EuclideanSpace ℝ (Fin d)) :
    mpmPredictorAcc mNode fInt fExt fDrag =
      fun I ↦ (1 / mNode I) • (fInt I + fExt I + fDrag I) := by rfl

@[simp, grind =] theorem mpmPredictorAcc_apply {nNodes d : ℕ} (mNode : Fin nNodes → ℝ)
    (fInt fExt fDrag : Fin nNodes → EuclideanSpace ℝ (Fin d)) (I : Fin nNodes) (i : Fin d) :
    mpmPredictorAcc mNode fInt fExt fDrag I i =
      (1 / mNode I) * (fInt I i + fExt I i + fDrag I i) := by
  simp only [mpmPredictorAcc_def, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]

/-- Nodal intermediate predictor velocity
$\dot{\boldsymbol{u}}_I^* = \dot{\boldsymbol{u}}_I^n + \Delta t \, \ddot{\boldsymbol{u}}_I^*$. -/
def mpmPredictorVel {nNodes d : ℕ} (uDotCurr : Fin nNodes → EuclideanSpace ℝ (Fin d)) (Δt : ℝ)
    (uDDotStar : Fin nNodes → EuclideanSpace ℝ (Fin d)) (I : Fin nNodes) :
    EuclideanSpace ℝ (Fin d) := uDotCurr I + Δt • uDDotStar I

theorem mpmPredictorVel_def {nNodes d : ℕ} (uDotCurr : Fin nNodes → EuclideanSpace ℝ (Fin d))
    (Δt : ℝ) (uDDotStar : Fin nNodes → EuclideanSpace ℝ (Fin d)) :
    mpmPredictorVel uDotCurr Δt uDDotStar = fun I ↦ uDotCurr I + Δt • uDDotStar I := by rfl

@[simp, grind =] theorem mpmPredictorVel_apply {nNodes d : ℕ}
    (uDotCurr : Fin nNodes → EuclideanSpace ℝ (Fin d)) (Δt : ℝ)
    (uDDotStar : Fin nNodes → EuclideanSpace ℝ (Fin d)) (I : Fin nNodes) (i : Fin d) :
    mpmPredictorVel uDotCurr Δt uDDotStar I i = uDotCurr I i + Δt * uDDotStar I i := by
  simp [mpmPredictorVel_def]

/-- Discrete porosity-weighted pressure Poisson Laplacian matrix
$L_{IJ} = \sum_p \theta_p^n \langle \nabla S_{Ip}, \nabla S_{Jp} \rangle V_p^n$. -/
def ppeLaplacianMatrix {nNodes nParticles d : ℕ} (θ V : Fin nParticles → ℝ)
    (gradS : Fin nNodes → Fin nParticles → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin nNodes) (Fin nNodes) ℝ :=
  Matrix.of fun I J ↦ ∑ p : Fin nParticles, θ p * ⟪gradS I p, gradS J p⟫_ℝ * V p

theorem ppeLaplacianMatrix_def {nNodes nParticles d : ℕ} (θ V : Fin nParticles → ℝ)
    (gradS : Fin nNodes → Fin nParticles → EuclideanSpace ℝ (Fin d)) :
    ppeLaplacianMatrix θ V gradS = Matrix.of fun I J ↦
      ∑ p : Fin nParticles, θ p * ⟪gradS I p, gradS J p⟫_ℝ * V p := by rfl

@[simp, grind =] theorem ppeLaplacianMatrix_apply {nNodes nParticles d : ℕ}
    (θ V : Fin nParticles → ℝ) (gradS : Fin nNodes → Fin nParticles → EuclideanSpace ℝ (Fin d))
    (I J : Fin nNodes) : ppeLaplacianMatrix θ V gradS I J =
      ∑ p : Fin nParticles, θ p * ⟪gradS I p, gradS J p⟫_ℝ * V p := by rfl

/-- Discrete pressure Poisson divergence operator
$\boldsymbol{D}_{IJ} = -(\rho / \Delta t) \sum_p (\theta_p^n S_{Ip} \nabla S_{Jp} +
\nabla \theta_p^n S_{Ip} S_{Jp}) V_p^n$. -/
def ppeDivergenceMatrix {nNodes nParticles d : ℕ} (ρ Δt : ℝ) (θ : Fin nParticles → ℝ)
    (gradθ : Fin nParticles → EuclideanSpace ℝ (Fin d)) (S : Fin nNodes → Fin nParticles → ℝ)
    (gradS : Fin nNodes → Fin nParticles → EuclideanSpace ℝ (Fin d)) (V : Fin nParticles → ℝ)
    (I J : Fin nNodes) : EuclideanSpace ℝ (Fin d) :=
  -(ρ / Δt) • ∑ p : Fin nParticles,
    V p • ((θ p * S I p) • gradS J p + (S I p * S J p) • gradθ p)

theorem ppeDivergenceMatrix_def {nNodes nParticles d : ℕ} (ρ Δt : ℝ) (θ : Fin nParticles → ℝ)
    (gradθ : Fin nParticles → EuclideanSpace ℝ (Fin d)) (S : Fin nNodes → Fin nParticles → ℝ)
    (gradS : Fin nNodes → Fin nParticles → EuclideanSpace ℝ (Fin d)) (V : Fin nParticles → ℝ) :
    ppeDivergenceMatrix ρ Δt θ gradθ S gradS V = fun I J ↦ -(ρ / Δt) • ∑ p : Fin nParticles,
      V p • ((θ p * S I p) • gradS J p + (S I p * S J p) • gradθ p) := by rfl

@[simp, grind =] theorem ppeDivergenceMatrix_apply {nNodes nParticles d : ℕ} (ρ Δt : ℝ)
    (θ : Fin nParticles → ℝ) (gradθ : Fin nParticles → EuclideanSpace ℝ (Fin d))
    (S : Fin nNodes → Fin nParticles → ℝ)
    (gradS : Fin nNodes → Fin nParticles → EuclideanSpace ℝ (Fin d)) (V : Fin nParticles → ℝ)
    (I J : Fin nNodes) (i : Fin d) :
    ppeDivergenceMatrix ρ Δt θ gradθ S gradS V I J i = -(ρ / Δt) * ∑ p : Fin nParticles,
      (θ p * S I p * gradS J p i + S I p * S J p * gradθ p i) * V p := by
  dsimp only [ppeDivergenceMatrix]; rw [PiLp.smul_apply, euclidean_sum_apply, smul_eq_mul]
  congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring

/-- Discrete corrector pressure-gradient operator
$\boldsymbol{G}_{IJ} = -\sum_p \theta_p^n S_{Ip} \nabla S_{Jp} V_p^n$. -/
def ppeGradientMatrix {nNodes nParticles d : ℕ} (θ : Fin nParticles → ℝ)
    (S : Fin nNodes → Fin nParticles → ℝ)
    (gradS : Fin nNodes → Fin nParticles → EuclideanSpace ℝ (Fin d)) (V : Fin nParticles → ℝ)
    (I J : Fin nNodes) : EuclideanSpace ℝ (Fin d) :=
  -∑ p : Fin nParticles, (θ p * S I p * V p) • gradS J p

theorem ppeGradientMatrix_def {nNodes nParticles d : ℕ} (θ : Fin nParticles → ℝ)
    (S : Fin nNodes → Fin nParticles → ℝ)
    (gradS : Fin nNodes → Fin nParticles → EuclideanSpace ℝ (Fin d)) (V : Fin nParticles → ℝ) :
    ppeGradientMatrix θ S gradS V =
      fun I J ↦ -∑ p : Fin nParticles, (θ p * S I p * V p) • gradS J p := by rfl

@[simp, grind =] theorem ppeGradientMatrix_apply {nNodes nParticles d : ℕ}
    (θ : Fin nParticles → ℝ) (S : Fin nNodes → Fin nParticles → ℝ)
    (gradS : Fin nNodes → Fin nParticles → EuclideanSpace ℝ (Fin d)) (V : Fin nParticles → ℝ)
    (I J : Fin nNodes) (i : Fin d) : ppeGradientMatrix θ S gradS V I J i =
      -∑ p : Fin nParticles, θ p * S I p * gradS J p i * V p := by
  dsimp only [ppeGradientMatrix]; rw [PiLp.neg_apply, euclidean_sum_apply, neg_inj]
  refine Finset.sum_congr rfl fun p _ ↦ ?_; simp only [PiLp.smul_apply, smul_eq_mul]; ring

/-- For spatially uniform porosity ($\nabla \theta_p^n = 0$), `ppeDivergenceMatrix` equals
$(\rho / \Delta t)$ times `ppeGradientMatrix`. -/
theorem ppeDivergenceMatrix_zero_gradPorosity {nNodes nParticles d : ℕ}
    (ρ Δt : ℝ) (θ : Fin nParticles → ℝ) (S : Fin nNodes → Fin nParticles → ℝ)
    (gradS : Fin nNodes → Fin nParticles → EuclideanSpace ℝ (Fin d))
    (V : Fin nParticles → ℝ) (I J : Fin nNodes) :
    ppeDivergenceMatrix ρ Δt θ (fun _ ↦ 0) S gradS V I J =
      (ρ / Δt) • ppeGradientMatrix θ S gradS V I J := by
  ext i
  simp only [ppeDivergenceMatrix_apply, PiLp.zero_apply, mul_zero, add_zero, PiLp.smul_apply,
    ppeGradientMatrix_apply, smul_eq_mul]; ring

/-- Nodal corrector velocity update
$\dot{\boldsymbol{u}}_I^{n+1} = \dot{\boldsymbol{u}}_I^* + (\Delta t / m_I^n) \sum_J p_J^{n+1}
\boldsymbol{G}_{IJ}$. -/
def mpmCorrectorVel {nNodes d : ℕ} (uDotStar : Fin nNodes → EuclideanSpace ℝ (Fin d)) (Δt : ℝ)
    (mNode : Fin nNodes → ℝ) (G : Fin nNodes → Fin nNodes → EuclideanSpace ℝ (Fin d))
    (pNext : Fin nNodes → ℝ) (I : Fin nNodes) : EuclideanSpace ℝ (Fin d) :=
  uDotStar I + (Δt / mNode I) • ∑ J : Fin nNodes, pNext J • G I J

theorem mpmCorrectorVel_def {nNodes d : ℕ} (uDotStar : Fin nNodes → EuclideanSpace ℝ (Fin d))
    (Δt : ℝ) (mNode : Fin nNodes → ℝ) (G : Fin nNodes → Fin nNodes → EuclideanSpace ℝ (Fin d))
    (pNext : Fin nNodes → ℝ) : mpmCorrectorVel uDotStar Δt mNode G pNext = fun I ↦
      uDotStar I + (Δt / mNode I) • ∑ J : Fin nNodes, pNext J • G I J := by rfl

@[simp, grind =] theorem mpmCorrectorVel_apply {nNodes d : ℕ}
    (uDotStar : Fin nNodes → EuclideanSpace ℝ (Fin d)) (Δt : ℝ) (mNode : Fin nNodes → ℝ)
    (G : Fin nNodes → Fin nNodes → EuclideanSpace ℝ (Fin d)) (pNext : Fin nNodes → ℝ)
    (I : Fin nNodes) (i : Fin d) : mpmCorrectorVel uDotStar Δt mNode G pNext I i =
      uDotStar I i + (Δt / mNode I) * ∑ J : Fin nNodes, pNext J * G I J i := by
  dsimp only [mpmCorrectorVel]
  rw [PiLp.add_apply, PiLp.smul_apply, euclidean_sum_apply, smul_eq_mul]; simp

/-- Nodal corrector acceleration
$\ddot{\boldsymbol{u}}_I^{n+1} = \ddot{\boldsymbol{u}}_I^* + (1 / m_I^n) \sum_J p_J^{n+1}
\boldsymbol{G}_{IJ}$. -/
def mpmCorrectorAcc {nNodes d : ℕ} (uDDotStar : Fin nNodes → EuclideanSpace ℝ (Fin d))
    (mNode : Fin nNodes → ℝ) (G : Fin nNodes → Fin nNodes → EuclideanSpace ℝ (Fin d))
    (pNext : Fin nNodes → ℝ) (I : Fin nNodes) : EuclideanSpace ℝ (Fin d) :=
  uDDotStar I + (1 / mNode I) • ∑ J : Fin nNodes, pNext J • G I J

theorem mpmCorrectorAcc_def {nNodes d : ℕ} (uDDotStar : Fin nNodes → EuclideanSpace ℝ (Fin d))
    (mNode : Fin nNodes → ℝ) (G : Fin nNodes → Fin nNodes → EuclideanSpace ℝ (Fin d))
    (pNext : Fin nNodes → ℝ) : mpmCorrectorAcc uDDotStar mNode G pNext = fun I ↦
      uDDotStar I + (1 / mNode I) • ∑ J : Fin nNodes, pNext J • G I J := by rfl

@[simp, grind =] theorem mpmCorrectorAcc_apply {nNodes d : ℕ}
    (uDDotStar : Fin nNodes → EuclideanSpace ℝ (Fin d)) (mNode : Fin nNodes → ℝ)
    (G : Fin nNodes → Fin nNodes → EuclideanSpace ℝ (Fin d)) (pNext : Fin nNodes → ℝ)
    (I : Fin nNodes) (i : Fin d) : mpmCorrectorAcc uDDotStar mNode G pNext I i =
      uDDotStar I i + (1 / mNode I) * ∑ J : Fin nNodes, pNext J * G I J i := by
  dsimp only [mpmCorrectorAcc]
  rw [PiLp.add_apply, PiLp.smul_apply, euclidean_sum_apply, smul_eq_mul]; simp

/-- Symmetry of the discrete pressure Poisson Laplacian matrix $\boldsymbol{L}$. -/
theorem ppeLaplacianMatrix_isSymm {nNodes nParticles d : ℕ} (θ V : Fin nParticles → ℝ)
    (gradS : Fin nNodes → Fin nParticles → EuclideanSpace ℝ (Fin d)) :
    (ppeLaplacianMatrix θ V gradS).IsSymm := by
  refine Matrix.IsSymm.ext fun I J ↦ ?_
  simp only [ppeLaplacianMatrix_apply]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [real_inner_comm]

/-- Exact particle-quadrature energy identity for the quadratic form of `ppeLaplacianMatrix`:
$\sum_{I, J} q_I L_{IJ} q_J = \sum_p \theta_p V_p \|\sum_I q_I \nabla S_{Ip}\|^2$. -/
theorem ppeLaplacianMatrix_quadForm_eq {nNodes nParticles d : ℕ} (θ V : Fin nParticles → ℝ)
    (gradS : Fin nNodes → Fin nParticles → EuclideanSpace ℝ (Fin d)) (q : Fin nNodes → ℝ) :
    (∑ I : Fin nNodes, ∑ J : Fin nNodes, q I * ppeLaplacianMatrix θ V gradS I J * q J) =
      ∑ p : Fin nParticles, θ p * V p * ‖∑ I : Fin nNodes, q I • gradS I p‖ ^ 2 := by
  have hL : ∀ I J : Fin nNodes, q I * ppeLaplacianMatrix θ V gradS I J * q J =
      ∑ p : Fin nParticles, θ p * V p * ⟪q I • gradS I p, q J • gradS J p⟫_ℝ := fun I J ↦ by
    rw [ppeLaplacianMatrix_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  simp_rw [hL]
  have h1 : ∀ I : Fin nNodes,
      (∑ J : Fin nNodes, ∑ p : Fin nParticles, θ p * V p * ⟪q I • gradS I p, q J • gradS J p⟫_ℝ) =
        ∑ p : Fin nParticles, ∑ J : Fin nNodes,
          θ p * V p * ⟪q I • gradS I p, q J • gradS J p⟫_ℝ := fun _ ↦ Finset.sum_comm
  simp_rw [h1]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp_rw [← Finset.mul_sum]; congr 1
  rw [← real_inner_self_eq_norm_sq (∑ I : Fin nNodes, q I • gradS I p), sum_inner]
  exact Finset.sum_congr rfl fun I _ ↦ (inner_sum _ _ _).symm

/-- Positive semi-definiteness of `ppeLaplacianMatrix` whenever $\theta_p \ge 0$ and
$V_p \ge 0$. -/
theorem ppeLaplacianMatrix_quadForm_nonneg {nNodes nParticles d : ℕ}
    {θ V : Fin nParticles → ℝ} (hθ : ∀ p, 0 ≤ θ p) (hV : ∀ p, 0 ≤ V p)
    (gradS : Fin nNodes → Fin nParticles → EuclideanSpace ℝ (Fin d)) (q : Fin nNodes → ℝ) :
    0 ≤ ∑ I : Fin nNodes, ∑ J : Fin nNodes, q I * ppeLaplacianMatrix θ V gradS I J * q J := by
  rw [ppeLaplacianMatrix_quadForm_eq]
  exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (mul_nonneg (hθ p) (hV p)) (sq_nonneg _)

/-- Constant-pressure nullspace of `ppeLaplacianMatrix`: if the nodal basis gradients satisfy the
partition-of-unity identity $\sum_J \nabla S_{Jp} = 0$ at every particle $p$, then the all-ones
pressure vector lies in the kernel of $\boldsymbol{L}$. -/
theorem ppeLaplacianMatrix_mulVec_ones {nNodes nParticles d : ℕ} (θ V : Fin nParticles → ℝ)
    {gradS : Fin nNodes → Fin nParticles → EuclideanSpace ℝ (Fin d)}
    (hpart : ∀ p, ∑ J : Fin nNodes, gradS J p = 0) :
    ppeLaplacianMatrix θ V gradS *ᵥ (fun _ ↦ 1) = 0 := by
  ext I
  simp only [Matrix.mulVec, dotProduct, ppeLaplacianMatrix_apply, mul_one, Pi.zero_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  have hp : (∑ J : Fin nNodes, θ p * ⟪gradS I p, gradS J p⟫_ℝ * V p) =
      θ p * V p * ⟪gradS I p, ∑ J : Fin nNodes, gradS J p⟫_ℝ := by
    rw [inner_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun J _ ↦ by ring
  rw [hp, hpart p, inner_zero_right, mul_zero]

/-- Gauge invariance of the unpinned discrete pressure Poisson system under constant pressure
shifts $q \mapsto q + c \mathbf{1}$, proving that Dirichlet pressure pinning is required for
unique solvability on any nonempty mesh. -/
theorem ppeLaplacianMatrix_mulVec_add_const {nNodes nParticles d : ℕ} (θ V : Fin nParticles → ℝ)
    {gradS : Fin nNodes → Fin nParticles → EuclideanSpace ℝ (Fin d)}
    (hpart : ∀ p, ∑ J : Fin nNodes, gradS J p = 0) (q : Fin nNodes → ℝ) (c : ℝ) :
    ppeLaplacianMatrix θ V gradS *ᵥ (q + fun _ ↦ c) = ppeLaplacianMatrix θ V gradS *ᵥ q := by
  have hc : (fun _ : Fin nNodes ↦ c) = c • (fun _ : Fin nNodes ↦ (1 : ℝ)) := by ext J; simp
  rw [hc, Matrix.mulVec_add, Matrix.mulVec_smul, ppeLaplacianMatrix_mulVec_ones θ V hpart,
    smul_zero, add_zero]

/-- Non-injectivity of unpinned `ppeLaplacianMatrix *ᵥ ·` on any mesh with
$n_{\mathrm{nodes}} > 0$ under partition-of-unity basis gradients. -/
theorem not_injective_ppeLaplacianMatrix_mulVec {nNodes nParticles d : ℕ} [NeZero nNodes]
    (θ V : Fin nParticles → ℝ) {gradS : Fin nNodes → Fin nParticles → EuclideanSpace ℝ (Fin d)}
    (hpart : ∀ p, ∑ J : Fin nNodes, gradS J p = 0) :
    ¬Function.Injective (ppeLaplacianMatrix θ V gradS *ᵥ ·) := by
  intro hinj
  have h0 := congrArg (fun v : Fin nNodes → ℝ ↦ v 0)
    (hinj (ppeLaplacianMatrix_mulVec_add_const θ V hpart 0 1))
  simp at h0

/-- Exact discrete acceleration splitting identity: for $\Delta t \neq 0$, dividing the total
predictor–corrector velocity increment
$\dot{\boldsymbol{u}}_I^{n+1} - \dot{\boldsymbol{u}}_I^n$ by $\Delta t$ equals
$\ddot{\boldsymbol{u}}_I^* + (1 / m_I^n) \sum_J p_J^{n+1} \boldsymbol{G}_{IJ}$. -/
theorem mpmCorrectorVel_diff_div_dt {nNodes d : ℕ}
    (uDotCurr : Fin nNodes → EuclideanSpace ℝ (Fin d)) {Δt : ℝ} (hΔt : Δt ≠ 0)
    (mNode : Fin nNodes → ℝ) (fInt fExt fDrag : Fin nNodes → EuclideanSpace ℝ (Fin d))
    (G : Fin nNodes → Fin nNodes → EuclideanSpace ℝ (Fin d))
    (pNext : Fin nNodes → ℝ) (I : Fin nNodes) :
    let uDDotStar := mpmPredictorAcc mNode fInt fExt fDrag
    let uDotStar := mpmPredictorVel uDotCurr Δt uDDotStar
    let uDotNext := mpmCorrectorVel uDotStar Δt mNode G pNext
    (1 / Δt) • (uDotNext I - uDotCurr I) =
      mpmPredictorAcc mNode fInt fExt fDrag I +
        (1 / mNode I) • ∑ J : Fin nNodes, pNext J • G I J ∧
    (1 / Δt) • (uDotNext I - uDotCurr I) = mpmCorrectorAcc uDDotStar mNode G pNext I := by
  intro uDDotStar uDotStar uDotNext
  have h1 : (1 / Δt) • (uDotNext I - uDotCurr I) =
      mpmPredictorAcc mNode fInt fExt fDrag I +
        (1 / mNode I) • ∑ J : Fin nNodes, pNext J • G I J := by
    ext i
    simp only [uDotNext, uDotStar, uDDotStar, PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply,
      mpmCorrectorVel_apply, mpmPredictorVel_apply, mpmPredictorAcc_apply, smul_eq_mul]
    rw [euclidean_sum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul]
    field_simp [hΔt]; ring
  exact ⟨h1, h1.trans (mpmCorrectorAcc_def uDDotStar mNode G pNext ▸ rfl)⟩

end DiscreteMPM

/-! ### Permeability Time-Step Restriction vs Unconditional Implicit Newmark-$\beta$ Stability -/

section SeepageTimeStepStability

/-- Explicit forward-Euler / fractional-step predictor seepage velocity update
$v^{n+1} = v^n + \Delta t (g - \widetilde{A} v^n)$ for one-dimensional gravity-driven linear-Darcy
flow. -/
def explicitSeepageStep (g A_tilde Δt v : ℝ) : ℝ := v + Δt * (g - A_tilde * v)

theorem explicitSeepageStep_def :
    explicitSeepageStep = fun g A_tilde Δt v ↦ v + Δt * (g - A_tilde * v) := by rfl

@[grind =] theorem explicitSeepageStep_apply (g A_tilde Δt v : ℝ) :
    explicitSeepageStep g A_tilde Δt v = v + Δt * (g - A_tilde * v) := by rfl

/-- Steady terminal Darcy seepage velocity $v_{\mathrm{eq}} = g / \widetilde{A}$ is a fixed point
of `explicitSeepageStep` whenever $\widetilde{A} \neq 0$. -/
@[simp, grind =] theorem explicitSeepageStep_fixed_point {g A_tilde : ℝ} (hA : A_tilde ≠ 0)
    (Δt : ℝ) : explicitSeepageStep g A_tilde Δt (g / A_tilde) = g / A_tilde := by
  rw [explicitSeepageStep_apply]; field_simp [hA]; ring

/-- Single-step perturbation recurrence around $g / \widetilde{A}$:
`explicitSeepageStep g A_tilde Δt v - g / A_tilde = (1 - A_tilde * Δt) * (v - g / A_tilde)`. -/
theorem explicitSeepageStep_sub_eq {g A_tilde : ℝ} (hA : A_tilde ≠ 0) (Δt v : ℝ) :
    explicitSeepageStep g A_tilde Δt v - g / A_tilde =
      (1 - A_tilde * Δt) * (v - g / A_tilde) := by
  rw [explicitSeepageStep_apply]; field_simp [hA]; ring

/-- Exact $m$-step error formula for iterated `explicitSeepageStep` around $g / \widetilde{A}$. -/
theorem explicitSeepageStep_iterate_sub_eq {g A_tilde : ℝ} (hA : A_tilde ≠ 0) (Δt v₀ : ℝ)
    (m : ℕ) : (explicitSeepageStep g A_tilde Δt)^[m] v₀ - g / A_tilde =
      (1 - A_tilde * Δt) ^ m * (v₀ - g / A_tilde) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', explicitSeepageStep_sub_eq hA, ih, pow_succ']; ring

/-- Necessary and sufficient non-expansive stability criterion for explicit linear-Darcy stepping
with $\widetilde{A} > 0$ and $\Delta t > 0$: $|1 - \widetilde{A} \Delta t| \le 1 \iff
\Delta t \le 2 / \widetilde{A}$. -/
theorem explicitSeepage_stable_iff {A_tilde Δt : ℝ} (hA : 0 < A_tilde) (hΔt : 0 < Δt) :
    |1 - A_tilde * Δt| ≤ 1 ↔ Δt ≤ 2 / A_tilde := by
  rw [abs_le, le_div_iff₀ hA]
  have hpos : 0 < A_tilde * Δt := mul_pos hA hΔt
  exact ⟨fun h ↦ by linarith [h.1, mul_comm Δt A_tilde],
    fun h ↦ ⟨by linarith [mul_comm Δt A_tilde], by linarith⟩⟩

/-- Necessary and sufficient strict contraction criterion for explicit linear-Darcy stepping with
$\widetilde{A} > 0$ and $\Delta t > 0$: $|1 - \widetilde{A} \Delta t| < 1 \iff
\Delta t < 2 / \widetilde{A}$. -/
theorem explicitSeepage_strict_contraction_iff {A_tilde Δt : ℝ} (hA : 0 < A_tilde)
    (hΔt : 0 < Δt) : |1 - A_tilde * Δt| < 1 ↔ Δt < 2 / A_tilde := by
  rw [abs_lt, lt_div_iff₀ hA]
  have hpos : 0 < A_tilde * Δt := mul_pos hA hΔt
  exact ⟨fun h ↦ by linarith [h.1, mul_comm Δt A_tilde],
    fun h ↦ ⟨by linarith [mul_comm Δt A_tilde], by linarith⟩⟩

/-- Expressing the critical explicit time step $2 / \widetilde{A}$ in terms of hydraulic
conductivity $K$ (`linearDragFromHydCond θ g K = θ * g / K`) gives $\Delta t_{\mathrm{crit}} =
2 K / (\theta g)$, directly proportional to $K$. -/
theorem explicitCriticalTimeStep_hydCond {θ g K : ℝ} (hθ : 0 < θ) (hg : 0 < g) (hK : 0 < K) :
    2 / linearDragFromHydCond θ g K = 2 * K / (θ * g) := by
  rw [linearDragFromHydCond_apply]; field_simp [hθ.ne', hg.ne', hK.ne']

/-- Subcritical convergence: when $0 < \Delta t < 2 / \widetilde{A}$ and $\widetilde{A} > 0$,
iterates of `explicitSeepageStep` converge to $g / \widetilde{A}$ for every initial velocity
$v_0$. -/
theorem explicitSeepage_tendsto_of_lt {g A_tilde Δt : ℝ}
    (hA : 0 < A_tilde) (hΔt : 0 < Δt) (hlt : Δt < 2 / A_tilde) (v₀ : ℝ) :
    Tendsto (fun m ↦ (explicitSeepageStep g A_tilde Δt)^[m] v₀) atTop (𝓝 (g / A_tilde)) := by
  have hpow := tendsto_pow_atTop_nhds_zero_of_abs_lt_one
    ((explicitSeepage_strict_contraction_iff hA hΔt).mpr hlt)
  have hdiff : Tendsto (fun m : ℕ ↦ (explicitSeepageStep g A_tilde Δt)^[m] v₀ - g / A_tilde)
      atTop (𝓝 0) := by
    simp_rw [explicitSeepageStep_iterate_sub_eq hA.ne']
    simpa only [zero_mul] using hpow.mul_const (v₀ - g / A_tilde)
  simpa only [sub_add_cancel, zero_add] using hdiff.add_const (g / A_tilde)

/-- Supercritical geometric blow-up: when $\widetilde{A} > 0$ and $\Delta t > 2 / \widetilde{A}$,
the error $|v^m - g / \widetilde{A}|$ diverges to $+\infty$ as $m \to \infty$ for every initial
velocity $v_0 \neq g / \widetilde{A}$. -/
theorem explicitSeepage_blowup_of_gt {g A_tilde Δt v₀ : ℝ}
    (hA : 0 < A_tilde) (hgt : 2 / A_tilde < Δt) (hv₀ : v₀ ≠ g / A_tilde) :
    1 < |1 - A_tilde * Δt| ∧
      Tendsto (fun m ↦ |(explicitSeepageStep g A_tilde Δt)^[m] v₀ - g / A_tilde|)
        atTop atTop := by
  have hmul : 2 < A_tilde * Δt := by
    have h := (div_lt_iff₀ hA).mp hgt
    linarith [mul_comm Δt A_tilde]
  have hamp : 1 < |1 - A_tilde * Δt| := lt_abs.mpr (Or.inr (by linarith))
  refine ⟨hamp, ?_⟩
  have hrew : (fun m : ℕ ↦ |(explicitSeepageStep g A_tilde Δt)^[m] v₀ - g / A_tilde|) =
      fun m : ℕ ↦ |1 - A_tilde * Δt| ^ m * |v₀ - g / A_tilde| := by
    ext m; rw [explicitSeepageStep_iterate_sub_eq hA.ne', abs_mul, abs_pow]
  rw [hrew]
  exact (tendsto_pow_atTop_atTop_of_one_lt hamp).atTop_mul_const
    (abs_pos.mpr (sub_ne_zero.mpr hv₀))

/-- Concrete verification of the high-permeability two-layer seepage regime
($\theta_1 = 0.5, K_1 = 0.1\,\mathrm{m/s}$, $\theta_2 = 0.3, K_2 = 0.01\,\mathrm{m/s}$,
$g = 9.81\,\mathrm{m/s^2}$, $\Delta t = 0.001\,\mathrm{s}$): both porous layers satisfy
$\Delta t < 2 / \widetilde{A}$ and converge to terminal Darcy seepage velocity. -/
theorem table2_set1_both_layers_converge (v₀ : ℝ) :
    let g : ℝ := 981 / 100
    let Δt : ℝ := 1 / 1000
    let A₁ := linearDragFromHydCond (1 / 2) g (1 / 10)
    let A₂ := linearDragFromHydCond (3 / 10) g (1 / 100)
    Δt < 2 / A₁ ∧ Δt < 2 / A₂ ∧
      Tendsto (fun m ↦ (explicitSeepageStep g A₁ Δt)^[m] v₀) atTop (𝓝 (g / A₁)) ∧
      Tendsto (fun m ↦ (explicitSeepageStep g A₂ Δt)^[m] v₀) atTop (𝓝 (g / A₂)) := by
  intro g Δt A₁ A₂
  have hA₁_val : A₁ = 981 / 20 := by
    dsimp only [A₁, g]; rw [linearDragFromHydCond_apply]; norm_num
  have hA₂_val : A₂ = 2943 / 10 := by
    dsimp only [A₂, g]; rw [linearDragFromHydCond_apply]; norm_num
  have hlt₁ : Δt < 2 / A₁ := by rw [hA₁_val]; dsimp only [Δt]; norm_num
  have hlt₂ : Δt < 2 / A₂ := by rw [hA₂_val]; dsimp only [Δt]; norm_num
  exact ⟨hlt₁, hlt₂,
    explicitSeepage_tendsto_of_lt (by rw [hA₁_val]; norm_num) (by dsimp only [Δt]; norm_num)
      hlt₁ v₀,
    explicitSeepage_tendsto_of_lt (by rw [hA₂_val]; norm_num) (by dsimp only [Δt]; norm_num)
      hlt₂ v₀⟩

/-- Concrete verification of the low-permeability sandy-loam seepage regime ($\theta_2 = 0.453$,
$K_2 = 3.03 \times 10^{-6}\,\mathrm{m/s}$, $g = 9.81\,\mathrm{m/s^2}$): the critical explicit time
step satisfies $2 / \widetilde{A}_2 < 2 \times 10^{-6}\,\mathrm{s} < 10^{-5}\,\mathrm{s}$, and at
the step $\Delta t = 1\,\mathrm{s}$ the amplification factor exceeds $10^6$, causing geometric
blow-up from every non-equilibrium initial velocity (including rest $v_0 = 0$). -/
theorem table2_set2_sandyLoam_blowup :
    let θ₂ : ℝ := 453 / 1000
    let K₂ : ℝ := 303 / 10 ^ 8
    let g : ℝ := 981 / 100
    let A_tilde₂ := linearDragFromHydCond θ₂ g K₂
    0 < 2 / A_tilde₂ ∧
      2 / A_tilde₂ < 2 * (10 : ℝ) ^ (-6 : ℤ) ∧
      2 / A_tilde₂ < (10 : ℝ) ^ (-5 : ℤ) ∧
      (10 : ℝ) ^ (6 : ℕ) < |1 - A_tilde₂ * 1| ∧
      (∀ v₀ : ℝ, v₀ ≠ g / A_tilde₂ →
        Tendsto (fun m ↦ |(explicitSeepageStep g A_tilde₂ 1)^[m] v₀ - g / A_tilde₂|)
          atTop atTop) ∧
      Tendsto (fun m ↦ |(explicitSeepageStep g A_tilde₂ 1)^[m] 0 - g / A_tilde₂|)
        atTop atTop := by
  intro θ₂ K₂ g A_tilde₂
  have hA_val : A_tilde₂ = 148131000 / 101 := by
    dsimp only [A_tilde₂, θ₂, K₂, g]; rw [linearDragFromHydCond_apply]; norm_num
  have hA_pos : 0 < A_tilde₂ := by rw [hA_val]; norm_num
  have hcrit_lt_one : 2 / A_tilde₂ < 1 := by rw [hA_val]; norm_num
  have hzero_ne : (0 : ℝ) ≠ g / A_tilde₂ := by rw [hA_val]; dsimp only [g]; norm_num
  exact ⟨by rw [hA_val]; norm_num, by rw [hA_val]; norm_num, by rw [hA_val]; norm_num,
    by rw [hA_val]; norm_num,
    fun v₀ hv₀ ↦ (explicitSeepage_blowup_of_gt hA_pos hcrit_lt_one hv₀).2,
    (explicitSeepage_blowup_of_gt hA_pos hcrit_lt_one hzero_ne).2⟩

/-- Implicit one-dimensional Newmark-$\beta$ seepage velocity update
$v^{n+1} = ((1 - (1 - \gamma_N) \widetilde{A} \Delta t) v^n + \Delta t \, g) /
(1 + \gamma_N \widetilde{A} \Delta t)$ solved from $a^{n+1} + \widetilde{A} v^{n+1} = g$ and
$v^{n+1} = v^n + \Delta t ((1 - \gamma_N) a^n + \gamma_N a^{n+1})$. -/
def implicitNewmarkSeepageStep (γ_N g A_tilde Δt v : ℝ) : ℝ :=
  ((1 - (1 - γ_N) * A_tilde * Δt) * v + Δt * g) / (1 + γ_N * A_tilde * Δt)

theorem implicitNewmarkSeepageStep_def : implicitNewmarkSeepageStep = fun γ_N g A_tilde Δt v ↦
    ((1 - (1 - γ_N) * A_tilde * Δt) * v + Δt * g) / (1 + γ_N * A_tilde * Δt) := by rfl

@[grind =] theorem implicitNewmarkSeepageStep_apply (γ_N g A_tilde Δt v : ℝ) :
    implicitNewmarkSeepageStep γ_N g A_tilde Δt v =
      ((1 - (1 - γ_N) * A_tilde * Δt) * v + Δt * g) / (1 + γ_N * A_tilde * Δt) := by rfl

/-- Homogeneous velocity/acceleration amplification factor
$(1 - (1 - \gamma_N) \widetilde{A} \Delta t) / (1 + \gamma_N \widetilde{A} \Delta t)$ of the
implicit Newmark-$\beta$ seepage scheme. -/
def implicitNewmarkSeepageAmp (γ_N A_tilde Δt : ℝ) : ℝ :=
  (1 - (1 - γ_N) * A_tilde * Δt) / (1 + γ_N * A_tilde * Δt)

theorem implicitNewmarkSeepageAmp_def : implicitNewmarkSeepageAmp = fun γ_N A_tilde Δt ↦
    (1 - (1 - γ_N) * A_tilde * Δt) / (1 + γ_N * A_tilde * Δt) := by rfl

@[grind =] theorem implicitNewmarkSeepageAmp_apply (γ_N A_tilde Δt : ℝ) :
    implicitNewmarkSeepageAmp γ_N A_tilde Δt =
      (1 - (1 - γ_N) * A_tilde * Δt) / (1 + γ_N * A_tilde * Δt) := by rfl

/-- Exact algebraic equivalence between the coupled implicit Newmark-$\beta$ kinematics
$v^{n+1} = v^n + \Delta t ((1 - \gamma_N) a^n + \gamma_N a^{n+1})$ under
$a^k + \widetilde{A} v^k = g$ and the explicit closed-form update `implicitNewmarkSeepageStep`. -/
theorem implicitNewmarkSeepageStep_iff {γ_N g A_tilde Δt v_n v_next a_n a_next : ℝ}
    (hden : 1 + γ_N * A_tilde * Δt ≠ 0)
    (hmom_n : a_n + A_tilde * v_n = g) (hmom_next : a_next + A_tilde * v_next = g) :
    v_next = v_n + Δt * ((1 - γ_N) * a_n + γ_N * a_next) ↔
      v_next = implicitNewmarkSeepageStep γ_N g A_tilde Δt v_n := by
  have ha_n : a_n = g - A_tilde * v_n := by linarith
  have ha_next : a_next = g - A_tilde * v_next := by linarith
  rw [ha_n, ha_next, implicitNewmarkSeepageStep_apply, eq_div_iff hden]
  constructor <;> intro h <;> linarith [show v_next * (1 + γ_N * A_tilde * Δt) =
    v_next + Δt * γ_N * A_tilde * v_next by ring,
    show (1 - (1 - γ_N) * A_tilde * Δt) * v_n + Δt * g =
      v_n + Δt * ((1 - γ_N) * (g - A_tilde * v_n) + γ_N * g) by ring]

/-- Perturbation recurrence of `implicitNewmarkSeepageStep` around $g / \widetilde{A}$. -/
theorem implicitNewmarkSeepageStep_sub_eq {γ_N g A_tilde Δt : ℝ}
    (hA : A_tilde ≠ 0) (hden : 1 + γ_N * A_tilde * Δt ≠ 0) (v : ℝ) :
    implicitNewmarkSeepageStep γ_N g A_tilde Δt v - g / A_tilde =
      implicitNewmarkSeepageAmp γ_N A_tilde Δt * (v - g / A_tilde) := by
  rw [implicitNewmarkSeepageStep_apply, implicitNewmarkSeepageAmp_apply]; field_simp [hA, hden]
  ring

/-- Exact $m$-step error recurrence for iterated `implicitNewmarkSeepageStep`. -/
theorem implicitNewmarkSeepageStep_iterate_sub_eq {γ_N g A_tilde Δt : ℝ}
    (hA : A_tilde ≠ 0) (hden : 1 + γ_N * A_tilde * Δt ≠ 0) (v₀ : ℝ) (m : ℕ) :
    (implicitNewmarkSeepageStep γ_N g A_tilde Δt)^[m] v₀ - g / A_tilde =
      implicitNewmarkSeepageAmp γ_N A_tilde Δt ^ m * (v₀ - g / A_tilde) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', implicitNewmarkSeepageStep_sub_eq hA hden, ih, pow_succ']
    ring

/-- Unconditional strict contraction of the implicit Newmark-$\beta$ seepage amplification factor:
whenever $\gamma_N \ge 1 / 2$, $\widetilde{A} > 0$, and $\Delta t > 0$,
$|1 - (1 - \gamma_N) \widetilde{A} \Delta t| / (1 + \gamma_N \widetilde{A} \Delta t) < 1$ holds
for every positive time increment without any permeability restriction. -/
theorem implicitNewmarkSeepageAmp_abs_lt_one {γ_N A_tilde Δt : ℝ}
    (hγ : 1 / 2 ≤ γ_N) (hA : 0 < A_tilde) (hΔt : 0 < Δt) :
    |implicitNewmarkSeepageAmp γ_N A_tilde Δt| < 1 := by
  have hz : 0 < A_tilde * Δt := mul_pos hA hΔt
  have hden_pos : 0 < 1 + γ_N * A_tilde * Δt := by
    have : 0 < γ_N * (A_tilde * Δt) := mul_pos (by linarith) hz
    linarith [show γ_N * A_tilde * Δt = γ_N * (A_tilde * Δt) by ring]
  rw [implicitNewmarkSeepageAmp_apply, abs_div, abs_of_pos hden_pos, div_lt_one hden_pos, abs_lt]
  have hnonpos : (1 - 2 * γ_N) * (A_tilde * Δt) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hz.le
  constructor <;> linarith [show (1 - γ_N) * A_tilde * Δt + γ_N * A_tilde * Δt = A_tilde * Δt by
    ring, show (1 - 2 * γ_N) * (A_tilde * Δt) =
      (1 - γ_N) * A_tilde * Δt - γ_N * A_tilde * Δt by ring]

/-- Unconditional asymptotic convergence of implicit Newmark-$\beta$ seepage stepping to terminal
Darcy velocity $g / \widetilde{A}$ for every $\gamma_N \ge 1 / 2$, $\widetilde{A} > 0$,
$\Delta t > 0$, and initial velocity $v_0$. -/
theorem implicitNewmarkSeepage_tendsto {γ_N g A_tilde Δt : ℝ}
    (hγ : 1 / 2 ≤ γ_N) (hA : 0 < A_tilde) (hΔt : 0 < Δt) (v₀ : ℝ) :
    Tendsto (fun m ↦ (implicitNewmarkSeepageStep γ_N g A_tilde Δt)^[m] v₀)
      atTop (𝓝 (g / A_tilde)) := by
  have hden : 1 + γ_N * A_tilde * Δt ≠ 0 := by
    have : 0 < γ_N * (A_tilde * Δt) := mul_pos (by linarith) (mul_pos hA hΔt)
    linarith [show γ_N * A_tilde * Δt = γ_N * (A_tilde * Δt) by ring]
  have hpow := tendsto_pow_atTop_nhds_zero_of_abs_lt_one
    (implicitNewmarkSeepageAmp_abs_lt_one hγ hA hΔt)
  have hdiff : Tendsto
      (fun m : ℕ ↦ (implicitNewmarkSeepageStep γ_N g A_tilde Δt)^[m] v₀ - g / A_tilde)
      atTop (𝓝 0) := by
    simp_rw [implicitNewmarkSeepageStep_iterate_sub_eq hA.ne' hden]
    simpa only [zero_mul] using hpow.mul_const (v₀ - g / A_tilde)
  simpa only [sub_add_cancel, zero_add] using hdiff.add_const (g / A_tilde)

/-- Sharpness of the $\gamma_N \ge 1 / 2$ condition: whenever $0 \le \gamma_N < 1 / 2$ and
$\widetilde{A} > 0$, any time step exceeding $2 / ((1 - 2 \gamma_N) \widetilde{A})$ makes
`|implicitNewmarkSeepageAmp γ_N A_tilde Δt| > 1`. -/
theorem implicitNewmarkSeepageAmp_gt_one_of_lt_half {γ_N A_tilde Δt : ℝ}
    (hγ₀ : 0 ≤ γ_N) (hγ : γ_N < 1 / 2) (hA : 0 < A_tilde)
    (hΔt : 2 / ((1 - 2 * γ_N) * A_tilde) < Δt) :
    1 < |implicitNewmarkSeepageAmp γ_N A_tilde Δt| := by
  have hprod_pos : 0 < (1 - 2 * γ_N) * A_tilde := mul_pos (by linarith) hA
  have hmul : 2 < (1 - 2 * γ_N) * A_tilde * Δt := by
    have h := (div_lt_iff₀ hprod_pos).mp hΔt
    linarith [mul_comm Δt ((1 - 2 * γ_N) * A_tilde)]
  have hΔt_pos : 0 < Δt := lt_trans (div_pos two_pos hprod_pos) hΔt
  have hden_pos : 0 < 1 + γ_N * A_tilde * Δt := by
    have : 0 ≤ γ_N * (A_tilde * Δt) := mul_nonneg hγ₀ (mul_pos hA hΔt_pos).le
    linarith [show γ_N * A_tilde * Δt = γ_N * (A_tilde * Δt) by ring]
  rw [implicitNewmarkSeepageAmp_apply, abs_div, abs_of_pos hden_pos, one_lt_div hden_pos, lt_abs]
  exact Or.inr (by linarith [show (1 - 2 * γ_N) * A_tilde * Δt =
    (1 - γ_N) * A_tilde * Δt - γ_N * A_tilde * Δt by ring])

/-- At the algorithmically dissipative parameter $\gamma_N = 1$ adopted in the mixed-MPM solver,
`implicitNewmarkSeepageAmp` equals $1 / (1 + \widetilde{A} \Delta t) \in (0, 1)$ for all
$\widetilde{A} > 0$ and $\Delta t > 0$, eliminating sign oscillations even in stiff
low-permeability porous layers. -/
theorem implicitNewmarkSeepageAmp_gamma_one {A_tilde Δt : ℝ} (hA : 0 < A_tilde) (hΔt : 0 < Δt) :
    implicitNewmarkSeepageAmp 1 A_tilde Δt = 1 / (1 + A_tilde * Δt) ∧
      implicitNewmarkSeepageAmp 1 A_tilde Δt ∈ Ioo 0 1 := by
  have hval : implicitNewmarkSeepageAmp 1 A_tilde Δt = 1 / (1 + A_tilde * Δt) := by
    rw [implicitNewmarkSeepageAmp_apply]; ring
  rw [hval]
  have hpos : 0 < A_tilde * Δt := mul_pos hA hΔt
  exact ⟨rfl, div_pos one_pos (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

end SeepageTimeStepStability

end Papers.arxiv_2402_11719

end
