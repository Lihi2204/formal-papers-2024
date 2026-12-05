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

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import PaperLib.Analysis.ConservationLaw.BarotropicWave
public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Isentropic Pipe Flow, Junction Coupling, and Hyperbolic Flux Splitting

This module formalizes the governing continuum model, network coupling conditions, and hyperbolic
flux splitting of Michael Redle and Michael Herty, *An Asymptotic-Preserving Scheme for Isentropic
Flow in Pipe Networks*, *Networks and Heterogeneous Media* **20**(1) (2025), 254–285
(`arXiv:2411.09162v1`):

1. **Isentropic pressure law and acoustic speed**:
   `isentropicPressure`, `isentropicPressureDeriv`, `isentropicSoundSpeed`, positivity, strict
   monotonicity, injectivity on $(0, \infty)$, and scalar derivative formulas.
2. **Dimensional and Mach-scaled pipe Euler systems** (`\label{sec2}`, `\eqref{eq:euler}`,
   `\eqref{eq:euler_eps}`, `\eqref{eq:vecform}`):
   `IsDimensionalPipeEulerSolution`, `refMachNumber`, `pipeAspectRatio`,
   `IsScaledPipeEulerSolution`, exact non-dimensionalization equivalence
   `isScaledPipeEulerSolution_iff_dimensional`, conservative state/flux/source vectors `pipeState`,
   `eulerFlux`, `frictionSource`, vector balance equivalence `isScaledPipeEulerSolution_iff_vector`,
   and the singular Darcy–Weisbach pressure-friction balance identity.
3. **Continuous junction coupling conditions and low-Mach limit** (`\label{sec2.2new}`,
   `\eqref{eq:cons_ru}`, `\eqref{eq:eq_p}`, `\eqref{eq:eq_ru}`, `\eqref{eq:p_loss}`):
   `IsJunctionMassConserved`, `IsEqualJunctionPressure`, `IsEqualJunctionMomentum`,
   `IsPressureLossJunction`, subsonic non-vacuum admissibility `IsAdmissibleSubsonicState` and
   `IsStrictlySubsonicState` with non-degenerate $\gamma = 5/3$ witnesses, and convergence of both
   momentum-flux and pressure-loss junction conditions to equal pressures as $\varepsilon \to 0^+$.
4. **Jacobian wave speeds, explicit CFL stiffness, and hyperbolic flux splitting**
   (`\label{sec2.1}`, `\eqref{eq:CFL_ex}`, `\eqref{eq:split}`–`\eqref{eq:alpha_a}`):
   `slowSplitFlux`, `fastSplitFlux`, exact flux decomposition, Fréchet Jacobians via
   `TauCeti.PDE.HyperbolicGTV.jacobianMatrix`, eigenpairs and strict hyperbolicity, stiff explicit
   CFL bound `explicitCflStep`, uniform $\varepsilon$-independent slow wave speeds for
   $\alpha = \varepsilon^b$ ($b \ge 2$), and divergence for $b < 2$ when $a < p'(\rho)$.

## Main declarations

- Pressure & PDE models: `ConservationLaw.PipeNetwork.isentropicPressure`,
  `ConservationLaw.PipeNetwork.isentropicPressureDeriv`,
  `ConservationLaw.PipeNetwork.isentropicSoundSpeed`,
  `ConservationLaw.PipeNetwork.IsDimensionalPipeEulerSolution`,
  `ConservationLaw.PipeNetwork.IsScaledPipeEulerSolution`,
  `ConservationLaw.PipeNetwork.isScaledPipeEulerSolution_iff_dimensional`,
  `ConservationLaw.PipeNetwork.pipeState`, `ConservationLaw.PipeNetwork.eulerFlux`,
  `ConservationLaw.PipeNetwork.frictionSource`,
  `ConservationLaw.PipeNetwork.isScaledPipeEulerSolution_iff_vector`,
  `ConservationLaw.PipeNetwork.mul_sq_momentum_eq_darcyWeisbach_residual`.
- Network junctions: `ConservationLaw.PipeNetwork.IsJunctionMassConserved`,
  `ConservationLaw.PipeNetwork.IsEqualJunctionPressure`,
  `ConservationLaw.PipeNetwork.IsEqualJunctionMomentum`,
  `ConservationLaw.PipeNetwork.IsPressureLossJunction`,
  `ConservationLaw.PipeNetwork.IsAdmissibleSubsonicState`,
  `ConservationLaw.PipeNetwork.IsStrictlySubsonicState`,
  `ConservationLaw.PipeNetwork.isEqualJunctionPressure_of_tendsto_momentum`,
  `ConservationLaw.PipeNetwork.isEqualJunctionPressure_of_tendsto_pressureLoss`.
- Hyperbolic flux splitting: `ConservationLaw.PipeNetwork.slowSplitFlux`,
  `ConservationLaw.PipeNetwork.fastSplitFlux`,
  `ConservationLaw.PipeNetwork.jacobianMatrix_eulerFlux`,
  `ConservationLaw.PipeNetwork.jacobianMatrix_slowSplitFlux`,
  `ConservationLaw.PipeNetwork.isStrictlyHyperbolicAt_eulerFlux`,
  `ConservationLaw.PipeNetwork.explicitCflStep`,
  `ConservationLaw.PipeNetwork.slowWaveDiscriminant`,
  `ConservationLaw.PipeNetwork.slowEigenvalueMinus`,
  `ConservationLaw.PipeNetwork.slowEigenvaluePlus`,
  `ConservationLaw.PipeNetwork.abs_slowEigenvaluePlus_le_uniform`,
  `ConservationLaw.PipeNetwork.tendsto_slowWaveDiscriminant_atTop_of_lt_two`.

## Source correspondence

- `main.tex` (`arXiv:2411.09162v1`):
  `\label{sec1}`, `\eqref{eq:euler}`, `\eqref{eq:euler_eps}`, `\eqref{eq:vecform}`,
  `\eqref{eq:cons_ru}`, `\eqref{eq:eq_p}`, `\eqref{eq:eq_ru}`, `\eqref{eq:p_loss}`,
  `\eqref{eq:CFL_ex}`, `\eqref{eq:split}`, `\eqref{eq:newvecform}`, `\eqref{eq:splitflux}`,
  `\eqref{eq:eigen}`, `\eqref{eq:alpha_a}`, `\label{rmk3.1}`.

## Formalization Notes

None for the declarations in this module; see `AsymptoticHierarchy.lean` and
`README.md#formalization-notes` for compiled-source statement discrepancies elsewhere in the
paper.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE.HyperbolicGTV

/-- Entrywise Fréchet Jacobian matrix `(∂f_i / ∂u_j)(u)` for `f : (Fin n → ℝ) → (Fin n → ℝ)`. -/
def jacobianMatrix {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (u : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun v ↦ f v i) u (Pi.single j 1)

private theorem jacobianMatrix_apply {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (u : Fin n → ℝ)
    (i j : Fin n) :
    jacobianMatrix f u i j = fderiv ℝ (fun v ↦ f v i) u (Pi.single j 1) := rfl

/-- Left eigenpair relation `l ᵥ* A = lam • l`. -/
def IsLeftEigenpair {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (l : Fin n → ℝ) : Prop :=
  Matrix.vecMul l A = lam • l

private theorem isLeftEigenpair_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (l : Fin n → ℝ) :
    IsLeftEigenpair A lam l ↔ Matrix.vecMul l A = lam • l := Iff.rfl

/-- Right eigenpair relation `A *ᵥ r = lam • r`. -/
def IsRightEigenpair {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (r : Fin n → ℝ) : Prop :=
  A.mulVec r = lam • r

private theorem isRightEigenpair_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (r : Fin n → ℝ) :
    IsRightEigenpair A lam r ↔ A.mulVec r = lam • r := Iff.rfl

/-- Pointwise strict hyperbolicity of `A` with ordered eigenvalues `lam` and dual left/right
eigenvector families `l`, `r`. -/
def IsStrictlyHyperbolicAt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (l r : Fin n → (Fin n → ℝ)) : Prop :=
  (∀ i j, i < j → lam i < lam j) ∧
  (∀ i, IsLeftEigenpair A (lam i) (l i)) ∧
  (∀ i, IsRightEigenpair A (lam i) (r i)) ∧
  (∀ i, dotProduct (l i) (r i) = 1)

end TauCeti.PDE.HyperbolicGTV

open Filter Set Topology ContinuousLinearMap
open TauCeti.PDE.HyperbolicGTV NumericalAnalysis.FiniteVolume

namespace ConservationLaw.PipeNetwork

/-! ### 1. Isentropic Pressure Law and Acoustic Speed -/

section PressureLaw

/-- Isentropic pressure law $p(\rho) = \rho^\gamma$ on real densities. -/
def isentropicPressure (γ ρ : ℝ) : ℝ := ρ ^ γ

theorem isentropicPressure_def (γ ρ : ℝ) : isentropicPressure γ ρ = ρ ^ γ := rfl

@[simp, grind =]
theorem isentropicPressure_one (γ : ℝ) : isentropicPressure γ 1 = 1 := by
  simp [isentropicPressure]

/-- Derivative $p'(\rho) = \gamma \rho^{\gamma - 1}$ of the isentropic pressure law on
$(0, \infty)$. -/
def isentropicPressureDeriv (γ ρ : ℝ) : ℝ := γ * ρ ^ (γ - 1)

theorem isentropicPressureDeriv_def (γ ρ : ℝ) :
    isentropicPressureDeriv γ ρ = γ * ρ ^ (γ - 1) := rfl

@[simp, grind =]
theorem isentropicPressureDeriv_one (γ : ℝ) : isentropicPressureDeriv γ 1 = γ := by
  simp [isentropicPressureDeriv]

/-- Scaled acoustic sound speed $c_\varepsilon(\rho) = \sqrt{p'(\rho)} / \varepsilon$. -/
def isentropicSoundSpeed (γ ε ρ : ℝ) : ℝ :=
  ConservationLaw.soundSpeed (isentropicPressureDeriv γ) ρ / ε

theorem isentropicSoundSpeed_def (γ ε ρ : ℝ) :
    isentropicSoundSpeed γ ε ρ =
      ConservationLaw.soundSpeed (isentropicPressureDeriv γ) ρ / ε := rfl

/-- Explicit radical formula $c_\varepsilon(\rho) = \sqrt{\gamma \rho^{\gamma - 1}} / \varepsilon$.
-/
theorem isentropicSoundSpeed_eq_sqrt_div (γ ε ρ : ℝ) :
    isentropicSoundSpeed γ ε ρ = Real.sqrt (isentropicPressureDeriv γ ρ) / ε := rfl

/-- Positivity of $p(\rho) = \rho^\gamma$ for $\rho > 0$. -/
theorem isentropicPressure_pos {γ ρ : ℝ} (hρ : 0 < ρ) : 0 < isentropicPressure γ ρ :=
  Real.rpow_pos_of_pos hρ γ

/-- Positivity of $p'(\rho) = \gamma \rho^{\gamma - 1}$ for $\gamma > 0$ and $\rho > 0$. -/
theorem isentropicPressureDeriv_pos {γ ρ : ℝ} (hγ : 0 < γ) (hρ : 0 < ρ) :
    0 < isentropicPressureDeriv γ ρ :=
  mul_pos hγ (Real.rpow_pos_of_pos hρ _)

/-- Nonnegativity of $p'(\rho)$ for $\gamma \ge 0$ and $\rho \ge 0$. -/
theorem isentropicPressureDeriv_nonneg {γ ρ : ℝ} (hγ : 0 ≤ γ) (hρ : 0 ≤ ρ) :
    0 ≤ isentropicPressureDeriv γ ρ :=
  mul_nonneg hγ (Real.rpow_nonneg hρ _)

/-- Positivity of $c_\varepsilon(\rho)$ for $\gamma > 0$, $\varepsilon > 0$, and $\rho > 0$. -/
theorem isentropicSoundSpeed_pos {γ ε ρ : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (hρ : 0 < ρ) :
    0 < isentropicSoundSpeed γ ε ρ :=
  div_pos (ConservationLaw.soundSpeed_pos (isentropicPressureDeriv_pos hγ hρ)) hε

/-- Square identity $c_\varepsilon(\rho)^2 = p'(\rho) / \varepsilon^2$ for $\gamma \ge 0$ and
$\rho \ge 0$. -/
theorem sq_isentropicSoundSpeed {γ ε ρ : ℝ} (hγ : 0 ≤ γ) (hρ : 0 ≤ ρ) :
    isentropicSoundSpeed γ ε ρ ^ 2 = isentropicPressureDeriv γ ρ / ε ^ 2 := by
  rw [isentropicSoundSpeed_def, div_pow,
    ConservationLaw.sq_soundSpeed (isentropicPressureDeriv_nonneg hγ hρ)]

/-- Scalar derivative `HasDerivAt (isentropicPressure γ) (isentropicPressureDeriv γ ρ) ρ` for
$\rho > 0$. -/
theorem hasDerivAt_isentropicPressure {γ ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (isentropicPressure γ) (isentropicPressureDeriv γ ρ) ρ :=
  Real.hasDerivAt_rpow_const (Or.inl hρ.ne')

/-- Strict monotonicity of $\rho \mapsto p(\rho)$ on $(0, \infty)$ for $\gamma > 0$. -/
theorem strictMonoOn_isentropicPressure {γ : ℝ} (hγ : 0 < γ) :
    StrictMonoOn (isentropicPressure γ) (Ioi 0) :=
  fun _ ha _ _ hab ↦ Real.rpow_lt_rpow (Set.mem_Ioi.mp ha).le hab hγ

/-- Strict monotonicity of $\rho \mapsto p'(\rho)$ on $(0, \infty)$ for $\gamma > 1$. -/
theorem strictMonoOn_isentropicPressureDeriv {γ : ℝ} (hγ : 1 < γ) :
    StrictMonoOn (isentropicPressureDeriv γ) (Ioi 0) := fun _ ha _ _ hab ↦
  mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow (Set.mem_Ioi.mp ha).le hab (sub_pos.mpr hγ)) (zero_lt_one.trans hγ)

/-- Injectivity of $\rho \mapsto p(\rho)$ on $(0, \infty)$ for $\gamma > 0$. -/
theorem isentropicPressure_injOn_Ioi {γ : ℝ} (hγ : 0 < γ) :
    InjOn (isentropicPressure γ) (Ioi 0) :=
  (strictMonoOn_isentropicPressure hγ).injOn

/-- Equal positive densities iff equal isentropic pressures when $\gamma > 0$. -/
theorem isentropicPressure_eq_iff {γ ρ₁ ρ₂ : ℝ} (hγ : 0 < γ) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) :
    isentropicPressure γ ρ₁ = isentropicPressure γ ρ₂ ↔ ρ₁ = ρ₂ :=
  (isentropicPressure_injOn_Ioi hγ).eq_iff hρ₁ hρ₂

end PressureLaw

/-! ### 2. Dimensional and Mach-Scaled Isentropic Pipe Euler Equations -/

section GoverningEquations

/-- Classical solution predicate for the dimensional 1D isentropic Euler system with Fanning wall
friction on $\Omega \subseteq \mathbb{R}^2$:
$\partial_t \rho + \partial_x (\rho u) = 0$ and
$\partial_t (\rho u) + \partial_x (\rho u^2 + p(\rho)) = -(\kappa / (2 D)) \rho u |u|$. -/
def IsDimensionalPipeEulerSolution (γ κ D : ℝ) (ρ u : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ Ω,
    DifferentiableAt ℝ (fun t ↦ ρ t p.2) p.1 ∧
    DifferentiableAt ℝ (fun x ↦ ρ p.1 x * u p.1 x) p.2 ∧
    DifferentiableAt ℝ (fun t ↦ ρ t p.2 * u t p.2) p.1 ∧
    DifferentiableAt ℝ (fun x ↦ ρ p.1 x * u p.1 x ^ 2 + isentropicPressure γ (ρ p.1 x)) p.2 ∧
    deriv (fun t ↦ ρ t p.2) p.1 + deriv (fun x ↦ ρ p.1 x * u p.1 x) p.2 = 0 ∧
    deriv (fun t ↦ ρ t p.2 * u t p.2) p.1 +
      deriv (fun x ↦ ρ p.1 x * u p.1 x ^ 2 + isentropicPressure γ (ρ p.1 x)) p.2 =
      -(κ / (2 * D)) * ρ p.1 p.2 * u p.1 p.2 * |u p.1 p.2|

@[simp, grind =]
theorem isDimensionalPipeEulerSolution_iff {γ κ D : ℝ} {ρ u : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} :
    IsDimensionalPipeEulerSolution γ κ D ρ u Ω ↔
      ∀ p ∈ Ω,
        DifferentiableAt ℝ (fun t ↦ ρ t p.2) p.1 ∧
        DifferentiableAt ℝ (fun x ↦ ρ p.1 x * u p.1 x) p.2 ∧
        DifferentiableAt ℝ (fun t ↦ ρ t p.2 * u t p.2) p.1 ∧
        DifferentiableAt ℝ (fun x ↦ ρ p.1 x * u p.1 x ^ 2 + isentropicPressure γ (ρ p.1 x)) p.2 ∧
        deriv (fun t ↦ ρ t p.2) p.1 + deriv (fun x ↦ ρ p.1 x * u p.1 x) p.2 = 0 ∧
        deriv (fun t ↦ ρ t p.2 * u t p.2) p.1 +
          deriv (fun x ↦ ρ p.1 x * u p.1 x ^ 2 + isentropicPressure γ (ρ p.1 x)) p.2 =
          -(κ / (2 * D)) * ρ p.1 p.2 * u p.1 p.2 * |u p.1 p.2| := Iff.rfl

/-- Reference Mach number $\mathrm{Ma} = w_0 \sqrt{\rho_0 / p_0}$. -/
def refMachNumber (w₀ ρ₀ p₀ : ℝ) : ℝ := w₀ * Real.sqrt (ρ₀ / p₀)

theorem refMachNumber_def (w₀ ρ₀ p₀ : ℝ) :
    refMachNumber w₀ ρ₀ p₀ = w₀ * Real.sqrt (ρ₀ / p₀) := rfl

/-- Pipe diameter-to-length aspect ratio $\delta = D / L$. -/
def pipeAspectRatio (D L : ℝ) : ℝ := D / L

theorem pipeAspectRatio_def (D L : ℝ) : pipeAspectRatio D L = D / L := rfl

/-- Classical solution predicate for the Mach- and friction-scaled dimensionless 1D isentropic
Euler system on $\Omega \subseteq \mathbb{R}^2$:
$\partial_t \rho + \partial_x (\rho u) = 0$ and
$\partial_t (\rho u) + \partial_x (\rho u^2 + p(\rho) / \varepsilon^2) =
-(C_\delta \kappa / (2 \varepsilon^2)) \rho u |u|$. -/
def IsScaledPipeEulerSolution (γ Cδ κ ε : ℝ) (ρ u : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ Ω,
    DifferentiableAt ℝ (fun t ↦ ρ t p.2) p.1 ∧
    DifferentiableAt ℝ (fun x ↦ ρ p.1 x * u p.1 x) p.2 ∧
    DifferentiableAt ℝ (fun t ↦ ρ t p.2 * u t p.2) p.1 ∧
    DifferentiableAt ℝ
      (fun x ↦ ρ p.1 x * u p.1 x ^ 2 + isentropicPressure γ (ρ p.1 x) / ε ^ 2) p.2 ∧
    deriv (fun t ↦ ρ t p.2) p.1 + deriv (fun x ↦ ρ p.1 x * u p.1 x) p.2 = 0 ∧
    deriv (fun t ↦ ρ t p.2 * u t p.2) p.1 +
      deriv (fun x ↦ ρ p.1 x * u p.1 x ^ 2 + isentropicPressure γ (ρ p.1 x) / ε ^ 2) p.2 =
      -(Cδ * κ / (2 * ε ^ 2)) * ρ p.1 p.2 * u p.1 p.2 * |u p.1 p.2|

@[simp, grind =]
theorem isScaledPipeEulerSolution_iff {γ Cδ κ ε : ℝ} {ρ u : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} :
    IsScaledPipeEulerSolution γ Cδ κ ε ρ u Ω ↔
      ∀ p ∈ Ω,
        DifferentiableAt ℝ (fun t ↦ ρ t p.2) p.1 ∧
        DifferentiableAt ℝ (fun x ↦ ρ p.1 x * u p.1 x) p.2 ∧
        DifferentiableAt ℝ (fun t ↦ ρ t p.2 * u t p.2) p.1 ∧
        DifferentiableAt ℝ
          (fun x ↦ ρ p.1 x * u p.1 x ^ 2 + isentropicPressure γ (ρ p.1 x) / ε ^ 2) p.2 ∧
        deriv (fun t ↦ ρ t p.2) p.1 + deriv (fun x ↦ ρ p.1 x * u p.1 x) p.2 = 0 ∧
        deriv (fun t ↦ ρ t p.2 * u t p.2) p.1 +
          deriv (fun x ↦ ρ p.1 x * u p.1 x ^ 2 + isentropicPressure γ (ρ p.1 x) / ε ^ 2) p.2 =
          -(Cδ * κ / (2 * ε ^ 2)) * ρ p.1 p.2 * u p.1 p.2 * |u p.1 p.2| := Iff.rfl

private lemma diffAt_and_deriv_mul_const {f : ℝ → ℝ} {c z : ℝ} (hc : c ≠ 0) :
    (DifferentiableAt ℝ (fun s ↦ f (c * s)) z ↔ DifferentiableAt ℝ f (c * z)) ∧
      deriv (fun s ↦ f (c * s)) z = c * deriv f (c * z) := by
  have h2 : f = (fun s ↦ f (c * s)) ∘ (fun s ↦ c⁻¹ * s) := by
    funext s; simp only [Function.comp_def, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  have hdiff : DifferentiableAt ℝ (fun s ↦ f (c * s)) z ↔ DifferentiableAt ℝ f (c * z) := by
    refine ⟨fun hd ↦ ?_, fun hd ↦ hd.comp z ((differentiableAt_id).const_mul c)⟩
    have hd2 : DifferentiableAt ℝ ((fun s ↦ f (c * s)) ∘ (fun s ↦ c⁻¹ * s)) (c * z) := by
      refine DifferentiableAt.comp (c * z) ?_ ((differentiableAt_id).const_mul c⁻¹)
      rwa [show c⁻¹ * (c * z) = z by rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]]
    simpa only [← h2] using hd2
  refine ⟨hdiff, ?_⟩
  by_cases hf : DifferentiableAt ℝ f (c * z)
  · have hd : HasDerivAt (fun s ↦ f (c * s)) (deriv f (c * z) * c) z :=
      hf.hasDerivAt.comp z (by simpa using (hasDerivAt_id z).const_mul c)
    rw [hd.deriv, mul_comm]
  · have hnd : ¬ DifferentiableAt ℝ (fun s ↦ f (c * s)) z := fun hd ↦ hf (hdiff.mp hd)
    rw [deriv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hf, mul_zero]

private lemma differentiableAt_const_mul_iff' {f : ℝ → ℝ} {a x : ℝ} (ha : a ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ a * f y) x ↔ DifferentiableAt ℝ f x :=
  ⟨fun h ↦ by simpa [← mul_assoc, inv_mul_cancel₀ ha] using h.const_mul a⁻¹,
    fun h ↦ h.const_mul a⟩

/-- Exact non-dimensionalization equivalence: under $w_0 = L / t_0$, $p_0 = \rho_0^\gamma$,
$\mathrm{Ma} = w_0 \sqrt{\rho_0 / p_0} = \varepsilon$, and
$\delta = D / L = \varepsilon^2 / C_\delta$ on globally nonnegative densities, $(\rho, u)$ solves
the dimensional Euler system on the scaled domain iff $(\widehat{\rho}, \widehat{u})$ solves
`IsScaledPipeEulerSolution`. -/
theorem isScaledPipeEulerSolution_iff_dimensional {γ κ D L t₀ ρ₀ p₀ w₀ Cδ ε : ℝ}
    {ρ u : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hL : 0 < L) (ht₀ : 0 < t₀) (hρ₀ : 0 < ρ₀) (hp₀ : 0 < p₀) (hε : 0 < ε)
    (hCδ : 0 < Cδ) (hw₀ : w₀ = L / t₀) (hp₀_eq : p₀ = isentropicPressure γ ρ₀)
    (hMa : refMachNumber w₀ ρ₀ p₀ = ε) (hδ : pipeAspectRatio D L = ε ^ 2 / Cδ)
    (hρ_nonneg : ∀ t x, 0 ≤ ρ t x) :
    IsScaledPipeEulerSolution γ Cδ κ ε
      (fun t x ↦ ρ (t₀ * t) (L * x) / ρ₀) (fun t x ↦ u (t₀ * t) (L * x) / w₀) Ω ↔
      IsDimensionalPipeEulerSolution γ κ D ρ u ((fun p : ℝ × ℝ ↦ (t₀ * p.1, L * p.2)) '' Ω) := by
  have hw₀_pos : 0 < w₀ := hw₀ ▸ div_pos hL ht₀
  have hMa_sq : ε ^ 2 = w₀ ^ 2 * ρ₀ / p₀ := by
    rw [← hMa, refMachNumber_def, mul_pow, Real.sq_sqrt (div_nonneg hρ₀.le hp₀.le), mul_div_assoc]
  have hD_inv : κ / (2 * D) = Cδ * κ / (2 * ε ^ 2 * L) := by
    have hDL : D = L * (ε ^ 2 / Cδ) := by
      rw [pipeAspectRatio_def] at hδ; rw [(div_eq_iff hL.ne').mp hδ, mul_comm]
    rw [hDL]; field_simp [hL.ne', hCδ.ne', hε.ne']
  have h_p : ∀ t x, isentropicPressure γ (ρ t x / ρ₀) / ε ^ 2 =
      isentropicPressure γ (ρ t x) / (ρ₀ * w₀ ^ 2) := fun t x ↦ by
    rw [isentropicPressure_def, Real.div_rpow (hρ_nonneg t x) hρ₀.le]
    change (isentropicPressure γ (ρ t x) / isentropicPressure γ ρ₀) / ε ^ 2 =
      isentropicPressure γ (ρ t x) / (ρ₀ * w₀ ^ 2)
    rw [← hp₀_eq, hMa_sq]
    field_simp [hp₀.ne', hρ₀.ne', hw₀_pos.ne']
  have h_fx : ∀ t y, (ρ t y / ρ₀) * (u t y / w₀) ^ 2 +
      isentropicPressure γ (ρ t y / ρ₀) / ε ^ 2 =
      (ρ₀ * w₀ ^ 2)⁻¹ * (ρ t y * u t y ^ 2 + isentropicPressure γ (ρ t y)) := fun t y ↦ by
    rw [h_p t y]; ring
  rw [isScaledPipeEulerSolution_iff, isDimensionalPipeEulerSolution_iff]
  simp only [Set.mem_image, forall_exists_index, and_imp, Prod.forall]
  have hpt : ∀ t x,
      (DifferentiableAt ℝ (fun s ↦ ρ (t₀ * s) (L * x) / ρ₀) t ∧
       DifferentiableAt ℝ (fun y ↦ (ρ (t₀ * t) (L * y) / ρ₀) * (u (t₀ * t) (L * y) / w₀)) x ∧
       DifferentiableAt ℝ (fun s ↦ (ρ (t₀ * s) (L * x) / ρ₀) * (u (t₀ * s) (L * x) / w₀)) t ∧
       DifferentiableAt ℝ (fun y ↦ (ρ (t₀ * t) (L * y) / ρ₀) * (u (t₀ * t) (L * y) / w₀) ^ 2 +
         isentropicPressure γ (ρ (t₀ * t) (L * y) / ρ₀) / ε ^ 2) x ∧
       deriv (fun s ↦ ρ (t₀ * s) (L * x) / ρ₀) t +
         deriv (fun y ↦ (ρ (t₀ * t) (L * y) / ρ₀) * (u (t₀ * t) (L * y) / w₀)) x = 0 ∧
       deriv (fun s ↦ (ρ (t₀ * s) (L * x) / ρ₀) * (u (t₀ * s) (L * x) / w₀)) t +
         deriv (fun y ↦ (ρ (t₀ * t) (L * y) / ρ₀) * (u (t₀ * t) (L * y) / w₀) ^ 2 +
           isentropicPressure γ (ρ (t₀ * t) (L * y) / ρ₀) / ε ^ 2) x =
         -(Cδ * κ / (2 * ε ^ 2)) * (ρ (t₀ * t) (L * x) / ρ₀) *
           (u (t₀ * t) (L * x) / w₀) * |u (t₀ * t) (L * x) / w₀|) ↔
      (DifferentiableAt ℝ (fun s ↦ ρ s (L * x)) (t₀ * t) ∧
       DifferentiableAt ℝ (fun y ↦ ρ (t₀ * t) y * u (t₀ * t) y) (L * x) ∧
       DifferentiableAt ℝ (fun s ↦ ρ s (L * x) * u s (L * x)) (t₀ * t) ∧
       DifferentiableAt ℝ
         (fun y ↦ ρ (t₀ * t) y * u (t₀ * t) y ^ 2 + isentropicPressure γ (ρ (t₀ * t) y)) (L * x) ∧
       deriv (fun s ↦ ρ s (L * x)) (t₀ * t) +
         deriv (fun y ↦ ρ (t₀ * t) y * u (t₀ * t) y) (L * x) = 0 ∧
       deriv (fun s ↦ ρ s (L * x) * u s (L * x)) (t₀ * t) +
         deriv (fun y ↦ ρ (t₀ * t) y * u (t₀ * t) y ^ 2 +
           isentropicPressure γ (ρ (t₀ * t) y)) (L * x) =
         -(κ / (2 * D)) * ρ (t₀ * t) (L * x) * u (t₀ * t) (L * x) *
           |u (t₀ * t) (L * x)|) := by
    intro t x
    have h1 := diffAt_and_deriv_mul_const (f := fun s ↦ ρ s (L * x)) ht₀.ne' (z := t)
    have h2 := diffAt_and_deriv_mul_const (f := fun y ↦ ρ (t₀ * t) y * u (t₀ * t) y) hL.ne' (z := x)
    have h3 := diffAt_and_deriv_mul_const (f := fun s ↦ ρ s (L * x) * u s (L * x)) ht₀.ne' (z := t)
    have h4 := diffAt_and_deriv_mul_const
      (f := fun y ↦ ρ (t₀ * t) y * u (t₀ * t) y ^ 2 + isentropicPressure γ (ρ (t₀ * t) y))
      hL.ne' (z := x)
    have heq_mass : (fun y ↦ (ρ (t₀ * t) (L * y) / ρ₀) * (u (t₀ * t) (L * y) / w₀)) =
        fun y ↦ (ρ₀ * w₀)⁻¹ * (ρ (t₀ * t) (L * y) * u (t₀ * t) (L * y)) := by funext y; ring
    have heq_momt : (fun s ↦ (ρ (t₀ * s) (L * x) / ρ₀) * (u (t₀ * s) (L * x) / w₀)) =
        fun s ↦ (ρ₀ * w₀)⁻¹ * (ρ (t₀ * s) (L * x) * u (t₀ * s) (L * x)) := by funext s; ring
    have heq_momx : (fun y ↦ (ρ (t₀ * t) (L * y) / ρ₀) * (u (t₀ * t) (L * y) / w₀) ^ 2 +
          isentropicPressure γ (ρ (t₀ * t) (L * y) / ρ₀) / ε ^ 2) =
        fun y ↦ (ρ₀ * w₀ ^ 2)⁻¹ * (ρ (t₀ * t) (L * y) * u (t₀ * t) (L * y) ^ 2 +
          isentropicPressure γ (ρ (t₀ * t) (L * y))) :=
      funext fun y ↦ h_fx (t₀ * t) (L * y)
    have d1 : (DifferentiableAt ℝ (fun s ↦ ρ (t₀ * s) (L * x) / ρ₀) t ↔
        DifferentiableAt ℝ (fun s ↦ ρ s (L * x)) (t₀ * t)) := by
      simp only [div_eq_inv_mul]
      rw [differentiableAt_const_mul_iff' (inv_ne_zero hρ₀.ne'), h1.1]
    have d2 : (DifferentiableAt ℝ
          (fun y ↦ (ρ (t₀ * t) (L * y) / ρ₀) * (u (t₀ * t) (L * y) / w₀)) x ↔
        DifferentiableAt ℝ (fun y ↦ ρ (t₀ * t) y * u (t₀ * t) y) (L * x)) := by
      rw [heq_mass, differentiableAt_const_mul_iff' (inv_ne_zero (mul_pos hρ₀ hw₀_pos).ne'), h2.1]
    have d3 : (DifferentiableAt ℝ
          (fun s ↦ (ρ (t₀ * s) (L * x) / ρ₀) * (u (t₀ * s) (L * x) / w₀)) t ↔
        DifferentiableAt ℝ (fun s ↦ ρ s (L * x) * u s (L * x)) (t₀ * t)) := by
      rw [heq_momt, differentiableAt_const_mul_iff' (inv_ne_zero (mul_pos hρ₀ hw₀_pos).ne'), h3.1]
    have d4 : (DifferentiableAt ℝ (fun y ↦ (ρ (t₀ * t) (L * y) / ρ₀) *
          (u (t₀ * t) (L * y) / w₀) ^ 2 + isentropicPressure γ (ρ (t₀ * t) (L * y) / ρ₀) / ε ^ 2)
          x ↔
        DifferentiableAt ℝ (fun y ↦ ρ (t₀ * t) y * u (t₀ * t) y ^ 2 +
          isentropicPressure γ (ρ (t₀ * t) y)) (L * x)) := by
      have hc_nz := inv_ne_zero (mul_pos hρ₀ (sq_pos_of_pos hw₀_pos)).ne'
      rw [heq_momx, differentiableAt_const_mul_iff' hc_nz, h4.1]
    have dv1 : deriv (fun s ↦ ρ (t₀ * s) (L * x) / ρ₀) t =
        (t₀ / ρ₀) * deriv (fun s ↦ ρ s (L * x)) (t₀ * t) := by
      simp only [div_eq_inv_mul, deriv_const_mul_field']; rw [h1.2]; ring
    have dv2 : deriv (fun y ↦ (ρ (t₀ * t) (L * y) / ρ₀) * (u (t₀ * t) (L * y) / w₀)) x =
        (L / (ρ₀ * w₀)) * deriv (fun y ↦ ρ (t₀ * t) y * u (t₀ * t) y) (L * x) := by
      simp only [heq_mass, deriv_const_mul_field']; rw [h2.2]; ring
    have dv3 : deriv (fun s ↦ (ρ (t₀ * s) (L * x) / ρ₀) * (u (t₀ * s) (L * x) / w₀)) t =
        (t₀ / (ρ₀ * w₀)) * deriv (fun s ↦ ρ s (L * x) * u s (L * x)) (t₀ * t) := by
      simp only [heq_momt, deriv_const_mul_field']; rw [h3.2]; ring
    have dv4 : deriv (fun y ↦ (ρ (t₀ * t) (L * y) / ρ₀) * (u (t₀ * t) (L * y) / w₀) ^ 2 +
          isentropicPressure γ (ρ (t₀ * t) (L * y) / ρ₀) / ε ^ 2) x =
        (L / (ρ₀ * w₀ ^ 2)) * deriv (fun y ↦ ρ (t₀ * t) y * u (t₀ * t) y ^ 2 +
          isentropicPressure γ (ρ (t₀ * t) y)) (L * x) := by
      simp only [heq_momx, deriv_const_mul_field']; rw [h4.2]; ring
    have hcoeff1 : L / (ρ₀ * w₀) = t₀ / ρ₀ := by rw [hw₀]; field_simp [hL.ne', ht₀.ne', hρ₀.ne']
    have hcoeff2 : t₀ / (ρ₀ * w₀) = L / (ρ₀ * w₀ ^ 2) := by
      rw [hw₀]; field_simp [hL.ne', ht₀.ne', hρ₀.ne']
    have hrhs : -(Cδ * κ / (2 * ε ^ 2)) * (ρ (t₀ * t) (L * x) / ρ₀) * (u (t₀ * t) (L * x) / w₀) *
          |u (t₀ * t) (L * x) / w₀| =
        (L / (ρ₀ * w₀ ^ 2)) *
          (-(κ / (2 * D)) * ρ (t₀ * t) (L * x) * u (t₀ * t) (L * x) * |u (t₀ * t) (L * x)|) := by
      rw [abs_div, abs_of_pos hw₀_pos, hD_inv]
      field_simp [hL.ne', hCδ.ne', hε.ne', hρ₀.ne', hw₀_pos.ne']
    have c1_nz : t₀ / ρ₀ ≠ 0 := (div_pos ht₀ hρ₀).ne'
    have c2_nz : L / (ρ₀ * w₀ ^ 2) ≠ 0 := (div_pos hL (mul_pos hρ₀ (sq_pos_of_pos hw₀_pos))).ne'
    rw [d1, d2, d3, d4, dv1, dv2, dv3, dv4, hcoeff1, hcoeff2, hrhs, ← mul_add, ← mul_add,
      mul_eq_zero_iff_left c1_nz, mul_eq_mul_left_iff]
    simp only [c2_nz, or_false]
  constructor
  · intro h _ _ t x hp hpair
    obtain ⟨ha, hb⟩ := Prod.mk.inj hpair
    rw [← ha, ← hb]
    exact (hpt t x).mp (h t x hp)
  · intro h a b hp
    exact (hpt a b).mpr (h (t₀ * a) (L * b) a b hp rfl)

/-- Conservative vector state $\bm{U}(\rho, u) = (\rho, \rho u)^\top \in \mathbb{R}^2$. -/
def pipeState (ρ u : ℝ) : Fin 2 → ℝ := ![ρ, ρ * u]

theorem pipeState_def (ρ u : ℝ) : pipeState ρ u = ![ρ, ρ * u] := rfl

@[simp, grind =] theorem pipeState_zero (ρ u : ℝ) : pipeState ρ u 0 = ρ := rfl
@[simp, grind =] theorem pipeState_one (ρ u : ℝ) : pipeState ρ u 1 = ρ * u := rfl

/-- Conservative flux $\bm{F}(\bm{U}) = (U_1, U_1^2 / U_0 + p(U_0) / \varepsilon^2)^\top$
for the scaled isentropic pipe Euler system. -/
def eulerFlux (γ ε : ℝ) (U : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![U 1, U 1 ^ 2 / U 0 + isentropicPressure γ (U 0) / ε ^ 2]

theorem eulerFlux_def (γ ε : ℝ) (U : Fin 2 → ℝ) :
    eulerFlux γ ε U = ![U 1, U 1 ^ 2 / U 0 + isentropicPressure γ (U 0) / ε ^ 2] := rfl

@[simp, grind =] theorem eulerFlux_zero (γ ε : ℝ) (U : Fin 2 → ℝ) : eulerFlux γ ε U 0 = U 1 := rfl
@[simp, grind =] theorem eulerFlux_one (γ ε : ℝ) (U : Fin 2 → ℝ) :
    eulerFlux γ ε U 1 = U 1 ^ 2 / U 0 + isentropicPressure γ (U 0) / ε ^ 2 := rfl

/-- Evaluation of `eulerFlux` at `pipeState ρ u` when $\rho \neq 0$. -/
theorem eulerFlux_pipeState {γ ε ρ u : ℝ} (hρ : ρ ≠ 0) :
    eulerFlux γ ε (pipeState ρ u) = ![ρ * u, ρ * u ^ 2 + isentropicPressure γ ρ / ε ^ 2] := by
  ext i; fin_cases i
  · simp
  · simp only [Fin.mk_one, eulerFlux_one, pipeState_zero, pipeState_one, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [show (ρ * u) ^ 2 / ρ = ρ * u ^ 2 by field_simp [hρ]]

/-- Wall-friction source vector
$\bm{S}(\bm{U}) = (0, -(C_\delta \kappa / (2 \varepsilon^2)) U_1 |U_1 / U_0|)^\top$. -/
def frictionSource (Cδ κ ε : ℝ) (U : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![0, -(Cδ * κ / (2 * ε ^ 2)) * U 1 * |U 1 / U 0|]

theorem frictionSource_def (Cδ κ ε : ℝ) (U : Fin 2 → ℝ) :
    frictionSource Cδ κ ε U = ![0, -(Cδ * κ / (2 * ε ^ 2)) * U 1 * |U 1 / U 0|] := rfl

@[simp, grind =] theorem frictionSource_zero (Cδ κ ε : ℝ) (U : Fin 2 → ℝ) :
    frictionSource Cδ κ ε U 0 = 0 := rfl
@[simp, grind =] theorem frictionSource_one (Cδ κ ε : ℝ) (U : Fin 2 → ℝ) :
    frictionSource Cδ κ ε U 1 = -(Cδ * κ / (2 * ε ^ 2)) * U 1 * |U 1 / U 0| := rfl

/-- Evaluation of `frictionSource` at `pipeState ρ u` when $\rho \neq 0$. -/
theorem frictionSource_pipeState {Cδ κ ε ρ u : ℝ} (hρ : ρ ≠ 0) :
    frictionSource Cδ κ ε (pipeState ρ u) =
      ![0, -(Cδ * κ / (2 * ε ^ 2)) * ρ * u * |u|] := by
  ext i; fin_cases i
  · simp
  · simp only [Fin.mk_one, frictionSource_one, pipeState_zero, pipeState_one,
      Matrix.cons_val_one, Matrix.cons_val_zero, mul_div_cancel_left₀ u hρ]
    ring

/-- Equivalence between `IsScaledPipeEulerSolution` and the conservative vector balance-law
formulation $\partial_t \bm{U} + \partial_x \bm{F}(\bm{U}) = \bm{S}(\bm{U})$ on
$\{\rho \neq 0\}$. -/
theorem isScaledPipeEulerSolution_iff_vector {γ Cδ κ ε : ℝ} {ρ u : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hρ_ne : ∀ t x, ρ t x ≠ 0) :
    IsScaledPipeEulerSolution γ Cδ κ ε ρ u Ω ↔
      ∀ p ∈ Ω, ∀ i : Fin 2,
        DifferentiableAt ℝ (fun t ↦ pipeState (ρ t p.2) (u t p.2) i) p.1 ∧
        DifferentiableAt ℝ (fun x ↦ eulerFlux γ ε (pipeState (ρ p.1 x) (u p.1 x)) i) p.2 ∧
        deriv (fun t ↦ pipeState (ρ t p.2) (u t p.2) i) p.1 +
          deriv (fun x ↦ eulerFlux γ ε (pipeState (ρ p.1 x) (u p.1 x)) i) p.2 =
          frictionSource Cδ κ ε (pipeState (ρ p.1 p.2) (u p.1 p.2)) i := by
  rw [isScaledPipeEulerSolution_iff]
  refine forall₂_congr fun p _ ↦ ?_
  have hf_fun : (fun x ↦ eulerFlux γ ε (pipeState (ρ p.1 x) (u p.1 x)) 1) =
      fun x ↦ ρ p.1 x * u p.1 x ^ 2 + isentropicPressure γ (ρ p.1 x) / ε ^ 2 := by
    funext y; rw [eulerFlux_pipeState (hρ_ne p.1 y)]; rfl
  have hfs : frictionSource Cδ κ ε (pipeState (ρ p.1 p.2) (u p.1 p.2)) 1 =
      -(Cδ * κ / (2 * ε ^ 2)) * ρ p.1 p.2 * u p.1 p.2 * |u p.1 p.2| := by
    rw [frictionSource_pipeState (hρ_ne p.1 p.2)]; rfl
  rw [Fin.forall_fin_two]
  simp only [pipeState_zero, pipeState_one, eulerFlux_zero, frictionSource_zero, hf_fun, hfs]
  tauto

/-- Multiplying the scaled momentum balance by $\varepsilon^2$ reveals the singular
Darcy–Weisbach balance residual
$\partial_x p(\rho) + (C_\delta \kappa / 2) \rho u |u| =
-\varepsilon^2 (\partial_t (\rho u) + \partial_x (\rho u^2))$. -/
theorem mul_sq_momentum_eq_darcyWeisbach_residual {γ Cδ κ ε : ℝ} (hε : ε ≠ 0)
    {ρ u : ℝ → ℝ → ℝ} {t x : ℝ}
    (h1 : DifferentiableAt ℝ (fun y ↦ ρ t y * u t y ^ 2) x)
    (h2 : DifferentiableAt ℝ (fun y ↦ isentropicPressure γ (ρ t y)) x)
    (hmom : deriv (fun s ↦ ρ s x * u s x) t +
        deriv (fun y ↦ ρ t y * u t y ^ 2 + isentropicPressure γ (ρ t y) / ε ^ 2) x =
        -(Cδ * κ / (2 * ε ^ 2)) * ρ t x * u t x * |u t x|) :
    deriv (fun y ↦ isentropicPressure γ (ρ t y)) x + (Cδ * κ / 2) * ρ t x * u t x * |u t x| =
      -ε ^ 2 * (deriv (fun s ↦ ρ s x * u s x) t + deriv (fun y ↦ ρ t y * u t y ^ 2) x) := by
  have hfun : (fun y ↦ ρ t y * u t y ^ 2 + isentropicPressure γ (ρ t y) / ε ^ 2) =
      fun y ↦ ρ t y * u t y ^ 2 + (ε ^ 2)⁻¹ * isentropicPressure γ (ρ t y) := by
    funext y; simp [div_eq_inv_mul]
  have hd_add : deriv (fun y ↦ ρ t y * u t y ^ 2 + isentropicPressure γ (ρ t y) / ε ^ 2) x =
      deriv (fun y ↦ ρ t y * u t y ^ 2) x +
        deriv (fun y ↦ isentropicPressure γ (ρ t y)) x / ε ^ 2 := by
    rw [hfun, deriv_fun_add h1 (h2.const_mul _), deriv_const_mul _ h2, inv_mul_eq_div]
  rw [hd_add] at hmom
  have hmul := congrArg (fun z ↦ ε ^ 2 * z) hmom
  have hlhs : ε ^ 2 * (deriv (fun s ↦ ρ s x * u s x) t +
      (deriv (fun y ↦ ρ t y * u t y ^ 2) x +
        deriv (fun y ↦ isentropicPressure γ (ρ t y)) x / ε ^ 2)) =
      ε ^ 2 * (deriv (fun s ↦ ρ s x * u s x) t + deriv (fun y ↦ ρ t y * u t y ^ 2) x) +
        deriv (fun y ↦ isentropicPressure γ (ρ t y)) x := by
    field_simp [hε]; ring
  have hrhs : ε ^ 2 * (-(Cδ * κ / (2 * ε ^ 2)) * ρ t x * u t x * |u t x|) =
      -(Cδ * κ / 2) * ρ t x * u t x * |u t x| := by
    field_simp [hε]
  rw [hlhs, hrhs] at hmul
  linarith

end GoverningEquations

/-! ### 3. Continuous Junction Coupling Conditions and Low-Mach Limit -/

section JunctionCoupling

/-- Conservation of mass flux at a junction of $K$ pipes with ingoing indices $k < m$ and
outgoing indices $\ell \ge m$: $\sum_{k < m} (\rho u)^{(k)} = \sum_{\ell \ge m} (\rho u)^{(\ell)}$.
-/
def IsJunctionMassConserved (m : ℕ) {K : ℕ} (ρ u : Fin K → ℝ) : Prop :=
  (Finset.univ.filter fun k : Fin K ↦ k.val < m).sum (fun k ↦ ρ k * u k) =
    (Finset.univ.filter fun l : Fin K ↦ m ≤ l.val).sum (fun l ↦ ρ l * u l)

@[simp, grind =]
theorem isJunctionMassConserved_iff (m : ℕ) {K : ℕ} {ρ u : Fin K → ℝ} :
    IsJunctionMassConserved m ρ u ↔
      (Finset.univ.filter fun k : Fin K ↦ k.val < m).sum (fun k ↦ ρ k * u k) =
        (Finset.univ.filter fun l : Fin K ↦ m ≤ l.val).sum (fun l ↦ ρ l * u l) := Iff.rfl

/-- Equal pressures at a junction: $p(\rho^{(k)}) = p(\rho^{(\ell)})$ for all ingoing $k < m$
and outgoing $\ell \ge m$. -/
def IsEqualJunctionPressure (γ : ℝ) (m : ℕ) {K : ℕ} (ρ : Fin K → ℝ) : Prop :=
  ∀ k l : Fin K, k.val < m → m ≤ l.val → isentropicPressure γ (ρ k) = isentropicPressure γ (ρ l)

@[simp, grind =]
theorem isEqualJunctionPressure_iff (γ : ℝ) (m : ℕ) {K : ℕ} {ρ : Fin K → ℝ} :
    IsEqualJunctionPressure γ m ρ ↔
      ∀ k l : Fin K, k.val < m → m ≤ l.val →
        isentropicPressure γ (ρ k) = isentropicPressure γ (ρ l) := Iff.rfl

/-- Under `IsEqualJunctionPressure` for positive densities and $\gamma > 0$, all ingoing and
outgoing pipes share equal densities $\rho^{(k)} = \rho^{(\ell)}$. -/
theorem eq_of_isEqualJunctionPressure {γ : ℝ} (hγ : 0 < γ) {m K : ℕ} {ρ : Fin K → ℝ}
    (hρ : ∀ i : Fin K, 0 < ρ i) (heq : IsEqualJunctionPressure γ m ρ)
    {k l : Fin K} (hk : k.val < m) (hl : m ≤ l.val) : ρ k = ρ l :=
  (isentropicPressure_eq_iff hγ (hρ k) (hρ l)).mp (heq k l hk hl)

/-- Equal momentum fluxes at a junction:
$\rho^{(k)} (u^{(k)})^2 + p(\rho^{(k)})/\varepsilon^2 =
\rho^{(\ell)} (u^{(\ell)})^2 + p(\rho^{(\ell)})/\varepsilon^2$. -/
def IsEqualJunctionMomentum (γ ε : ℝ) (m : ℕ) {K : ℕ} (ρ u : Fin K → ℝ) : Prop :=
  ∀ k l : Fin K, k.val < m → m ≤ l.val →
    ρ k * u k ^ 2 + isentropicPressure γ (ρ k) / ε ^ 2 =
      ρ l * u l ^ 2 + isentropicPressure γ (ρ l) / ε ^ 2

@[simp, grind =]
theorem isEqualJunctionMomentum_iff (γ ε : ℝ) (m : ℕ) {K : ℕ} {ρ u : Fin K → ℝ} :
    IsEqualJunctionMomentum γ ε m ρ u ↔
      ∀ k l : Fin K, k.val < m → m ≤ l.val →
        ρ k * u k ^ 2 + isentropicPressure γ (ρ k) / ε ^ 2 =
          ρ l * u l ^ 2 + isentropicPressure γ (ρ l) / ε ^ 2 := Iff.rfl

/-- Junction pressure-loss coupling condition:
$p(\rho^{(k)})/\varepsilon^2 = p(\rho^{(\ell)})/\varepsilon^2 - h_{k,\ell}$. -/
def IsPressureLossJunction (γ ε : ℝ) (m : ℕ) {K : ℕ} (hLoss : Fin K → Fin K → ℝ)
    (ρ : Fin K → ℝ) : Prop :=
  ∀ k l : Fin K, k.val < m → m ≤ l.val →
    isentropicPressure γ (ρ k) / ε ^ 2 = isentropicPressure γ (ρ l) / ε ^ 2 - hLoss k l

@[simp, grind =]
theorem isPressureLossJunction_iff (γ ε : ℝ) (m : ℕ) {K : ℕ} {hLoss : Fin K → Fin K → ℝ}
    {ρ : Fin K → ℝ} :
    IsPressureLossJunction γ ε m hLoss ρ ↔
      ∀ k l : Fin K, k.val < m → m ≤ l.val →
        isentropicPressure γ (ρ k) / ε ^ 2 =
          isentropicPressure γ (ρ l) / ε ^ 2 - hLoss k l := Iff.rfl

/-- Admissible non-vacuum nonnegative-flow subsonic state
($\rho > 0$ and $0 \le u \le c_\varepsilon(\rho)$) for well-posedness of the network Euler
problem. -/
def IsAdmissibleSubsonicState (γ ε ρ u : ℝ) : Prop :=
  0 < ρ ∧ 0 ≤ u ∧ u ≤ isentropicSoundSpeed γ ε ρ

@[simp, grind =]
theorem isAdmissibleSubsonicState_iff (γ ε ρ u : ℝ) :
    IsAdmissibleSubsonicState γ ε ρ u ↔ 0 < ρ ∧ 0 ≤ u ∧ u ≤ isentropicSoundSpeed γ ε ρ := Iff.rfl

/-- Strict subsonic non-vacuum state ($\rho > 0$ and $|u| < c_\varepsilon(\rho)$), used for
invertibility of the junction Newton Jacobian. -/
def IsStrictlySubsonicState (γ ε ρ u : ℝ) : Prop :=
  0 < ρ ∧ |u| < isentropicSoundSpeed γ ε ρ

@[simp, grind =]
theorem isStrictlySubsonicState_iff (γ ε ρ u : ℝ) :
    IsStrictlySubsonicState γ ε ρ u ↔ 0 < ρ ∧ |u| < isentropicSoundSpeed γ ε ρ := Iff.rfl

/-- Concrete non-degenerate $\gamma = 5/3$ witness satisfying both strict and non-strict subsonic
admissibility, together with non-trivial 1-to-2 junction mass and pressure conservation. -/
theorem exists_subsonic_1to2_junction_witness :
    ∃ (ρ u : Fin 3 → ℝ),
      IsJunctionMassConserved 1 ρ u ∧
      IsEqualJunctionPressure (5 / 3) 1 ρ ∧
      (∀ i : Fin 3, IsAdmissibleSubsonicState (5 / 3) (1 / 10) (ρ i) (u i)) ∧
      (∀ i : Fin 3, IsStrictlySubsonicState (5 / 3) (1 / 10) (ρ i) (u i)) := by
  have hsqrt : (1 : ℝ) < Real.sqrt (5 / 3) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hcs : (10 : ℝ) < isentropicSoundSpeed (5 / 3) (1 / 10) 1 := by
    rw [isentropicSoundSpeed_eq_sqrt_div, isentropicPressureDeriv_one]
    rw [show Real.sqrt (5 / 3) / (1 / 10 : ℝ) = 10 * Real.sqrt (5 / 3) by ring]; linarith
  refine ⟨![1, 1, 1], ![1, 1 / 2, 1 / 2], ?_, ?_, ?_, ?_⟩
  · rw [isJunctionMassConserved_iff, Finset.sum_filter, Finset.sum_filter,
      Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num
  · intro k l hk hl; fin_cases k <;> fin_cases l <;> simp at hk hl ⊢
  · intro i; fin_cases i <;> simp [IsAdmissibleSubsonicState] <;> linarith
  · intro i; fin_cases i <;> simp [IsStrictlySubsonicState] <;> norm_num <;> linarith

/-- Low-Mach junction limit for equal momentum fluxes: if $(\rho_\varepsilon, u_\varepsilon)$
satisfies `IsEqualJunctionMomentum` for small $\varepsilon > 0$ and converges to $(\rho_0, u_0)$ as
$\varepsilon \to 0^+$, then $\rho_0$ satisfies `IsEqualJunctionPressure`. -/
theorem isEqualJunctionPressure_of_tendsto_momentum {γ : ℝ} {m K : ℕ}
    {ρ u : ℝ → Fin K → ℝ} {ρ₀ u₀ : Fin K → ℝ}
    (hρ_pos : ∀ k : Fin K, 0 < ρ₀ k)
    (hρ_lim : ∀ k : Fin K, Tendsto (fun ε ↦ ρ ε k) (nhdsWithin 0 (Ioi 0)) (nhds (ρ₀ k)))
    (hu_lim : ∀ k : Fin K, Tendsto (fun ε ↦ u ε k) (nhdsWithin 0 (Ioi 0)) (nhds (u₀ k)))
    (hmom : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), IsEqualJunctionMomentum γ ε m (ρ ε) (u ε)) :
    IsEqualJunctionPressure γ m ρ₀ := by
  intro k l hk hl
  have hdiff_eq : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
      isentropicPressure γ (ρ ε k) - isentropicPressure γ (ρ ε l) =
        ε ^ 2 * (ρ ε l * u ε l ^ 2 - ρ ε k * u ε k ^ 2) := by
    filter_upwards [hmom, self_mem_nhdsWithin] with ε hε hε_pos
    have hε_ne : ε ≠ 0 := (Set.mem_Ioi.mp hε_pos).ne'
    have hmul := congrArg (fun z ↦ ε ^ 2 * z) (hε k l hk hl)
    have hlhs : ε ^ 2 * (ρ ε k * u ε k ^ 2 + isentropicPressure γ (ρ ε k) / ε ^ 2) =
        ε ^ 2 * (ρ ε k * u ε k ^ 2) + isentropicPressure γ (ρ ε k) := by
      field_simp [hε_ne]
    have hrhs : ε ^ 2 * (ρ ε l * u ε l ^ 2 + isentropicPressure γ (ρ ε l) / ε ^ 2) =
        ε ^ 2 * (ρ ε l * u ε l ^ 2) + isentropicPressure γ (ρ ε l) := by
      field_simp [hε_ne]
    rw [hlhs, hrhs] at hmul; linarith
  have hcont : ∀ j : Fin K, ContinuousAt (isentropicPressure γ) (ρ₀ j) := fun j ↦
    (hasDerivAt_isentropicPressure (hρ_pos j)).continuousAt
  have hl_lhs : Tendsto (fun ε ↦ isentropicPressure γ (ρ ε k) - isentropicPressure γ (ρ ε l))
      (nhdsWithin 0 (Ioi 0)) (nhds (isentropicPressure γ (ρ₀ k) - isentropicPressure γ (ρ₀ l))) :=
    ((hcont k).tendsto.comp (hρ_lim k)).sub ((hcont l).tendsto.comp (hρ_lim l))
  have hl_rhs : Tendsto (fun ε : ℝ ↦ ε ^ 2 * (ρ ε l * u ε l ^ 2 - ρ ε k * u ε k ^ 2))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hε2 : Tendsto (fun ε : ℝ ↦ ε ^ 2) (nhdsWithin 0 (Ioi 0)) (nhds (0 ^ 2)) :=
      ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hf := ((hρ_lim l).mul ((hu_lim l).pow 2)).sub ((hρ_lim k).mul ((hu_lim k).pow 2))
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] using hε2.mul hf
  exact sub_eq_zero.mp (tendsto_nhds_unique (hl_lhs.congr' hdiff_eq) hl_rhs)

/-- Low-Mach junction limit for pressure-loss coupling: if $\rho_\varepsilon$ satisfies
`IsPressureLossJunction` for small $\varepsilon > 0$ and $\rho_\varepsilon \to \rho_0$ as
$\varepsilon \to 0^+$, then $\rho_0$ satisfies `IsEqualJunctionPressure`. -/
theorem isEqualJunctionPressure_of_tendsto_pressureLoss {γ : ℝ} {m K : ℕ}
    {hLoss : Fin K → Fin K → ℝ} {ρ : ℝ → Fin K → ℝ} {ρ₀ : Fin K → ℝ}
    (hρ_pos : ∀ k : Fin K, 0 < ρ₀ k)
    (hρ_lim : ∀ k : Fin K, Tendsto (fun ε ↦ ρ ε k) (nhdsWithin 0 (Ioi 0)) (nhds (ρ₀ k)))
    (hpl : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), IsPressureLossJunction γ ε m hLoss (ρ ε)) :
    IsEqualJunctionPressure γ m ρ₀ := by
  intro k l hk hl
  have hdiff_eq : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
      isentropicPressure γ (ρ ε k) - isentropicPressure γ (ρ ε l) = -(ε ^ 2 * hLoss k l) := by
    filter_upwards [hpl, self_mem_nhdsWithin] with ε hε hε_pos
    have hε_ne : ε ≠ 0 := (Set.mem_Ioi.mp hε_pos).ne'
    have hmul := congrArg (fun z ↦ ε ^ 2 * z) (hε k l hk hl)
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 hε_ne), mul_sub,
      mul_div_cancel₀ _ (pow_ne_zero 2 hε_ne)] at hmul
    linarith
  have hcont : ∀ j : Fin K, ContinuousAt (isentropicPressure γ) (ρ₀ j) := fun j ↦
    (hasDerivAt_isentropicPressure (hρ_pos j)).continuousAt
  have hl_lhs : Tendsto (fun ε ↦ isentropicPressure γ (ρ ε k) - isentropicPressure γ (ρ ε l))
      (nhdsWithin 0 (Ioi 0)) (nhds (isentropicPressure γ (ρ₀ k) - isentropicPressure γ (ρ₀ l))) :=
    ((hcont k).tendsto.comp (hρ_lim k)).sub ((hcont l).tendsto.comp (hρ_lim l))
  have hl_rhs : Tendsto (fun ε : ℝ ↦ -(ε ^ 2 * hLoss k l)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hε2 : Tendsto (fun ε : ℝ ↦ ε ^ 2) (nhdsWithin 0 (Ioi 0)) (nhds (0 ^ 2)) :=
      ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa using (hε2.mul tendsto_const_nhds).neg
  exact sub_eq_zero.mp (tendsto_nhds_unique (hl_lhs.congr' hdiff_eq) hl_rhs)

end JunctionCoupling

/-! ### 4. Jacobian Wave Speeds, Explicit CFL Stiffness, and Hyperbolic Flux Splitting -/

section FluxSplitting

/-- Non-stiff (slow) split flux
$\widetilde{\bm{F}}(\bm{U}) = (\alpha U_1, U_1^2 / U_0 + (p(U_0) - a U_0) / \varepsilon^2)^\top$. -/
def slowSplitFlux (γ ε α a : ℝ) (U : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![α * U 1, U 1 ^ 2 / U 0 + (isentropicPressure γ (U 0) - a * U 0) / ε ^ 2]

theorem slowSplitFlux_def (γ ε α a : ℝ) (U : Fin 2 → ℝ) : slowSplitFlux γ ε α a U =
    ![α * U 1, U 1 ^ 2 / U 0 + (isentropicPressure γ (U 0) - a * U 0) / ε ^ 2] := rfl

@[simp, grind =] theorem slowSplitFlux_zero (γ ε α a : ℝ) (U : Fin 2 → ℝ) :
    slowSplitFlux γ ε α a U 0 = α * U 1 := rfl
@[simp, grind =] theorem slowSplitFlux_one (γ ε α a : ℝ) (U : Fin 2 → ℝ) :
    slowSplitFlux γ ε α a U 1 = U 1 ^ 2 / U 0 + (isentropicPressure γ (U 0) - a * U 0) / ε ^ 2 :=
  rfl

/-- Evaluation of `slowSplitFlux` on `pipeState ρ u` for $\rho \neq 0$. -/
theorem slowSplitFlux_pipeState {γ ε α a ρ u : ℝ} (hρ : ρ ≠ 0) :
    slowSplitFlux γ ε α a (pipeState ρ u) =
      ![α * (ρ * u), ρ * u ^ 2 + (isentropicPressure γ ρ - a * ρ) / ε ^ 2] := by
  ext i; fin_cases i
  · simp
  · simp [show (ρ * u) ^ 2 / ρ = ρ * u ^ 2 by field_simp [hρ]]

/-- Stiff (fast) linear split flux
$\widehat{\bm{F}}(\bm{U}) = ((1 - \alpha) U_1, a U_0 / \varepsilon^2)^\top$. -/
def fastSplitFlux (ε α a : ℝ) (U : Fin 2 → ℝ) : Fin 2 → ℝ := ![(1 - α) * U 1, a * U 0 / ε ^ 2]

theorem fastSplitFlux_def (ε α a : ℝ) (U : Fin 2 → ℝ) :
    fastSplitFlux ε α a U = ![(1 - α) * U 1, a * U 0 / ε ^ 2] := rfl

@[simp, grind =] theorem fastSplitFlux_zero (ε α a : ℝ) (U : Fin 2 → ℝ) :
    fastSplitFlux ε α a U 0 = (1 - α) * U 1 := rfl
@[simp, grind =] theorem fastSplitFlux_one (ε α a : ℝ) (U : Fin 2 → ℝ) :
    fastSplitFlux ε α a U 1 = a * U 0 / ε ^ 2 := rfl

/-- Evaluation of `fastSplitFlux` on `pipeState ρ u`. -/
@[simp] theorem fastSplitFlux_pipeState (ε α a ρ u : ℝ) :
    fastSplitFlux ε α a (pipeState ρ u) = ![(1 - α) * (ρ * u), a * ρ / ε ^ 2] := by
  ext i; fin_cases i <;> simp

/-- Exact flux decomposition $\widetilde{\bm{F}}(\bm{U}) + \widehat{\bm{F}}(\bm{U}) =
\bm{F}(\bm{U})$. -/
@[simp] theorem slowSplitFlux_add_fastSplitFlux (γ ε α a : ℝ) (U : Fin 2 → ℝ) :
    slowSplitFlux γ ε α a U + fastSplitFlux ε α a U = eulerFlux γ ε U := by
  ext i; fin_cases i <;> simp <;> ring

/-- At $(\alpha, a) = (1, 0)$, `slowSplitFlux` recovers `eulerFlux`. -/
@[simp] theorem slowSplitFlux_one_zero (γ ε : ℝ) : slowSplitFlux γ ε 1 0 = eulerFlux γ ε := by
  ext U i; fin_cases i <;> simp

/-- Exact Fréchet Jacobian matrix of `slowSplitFlux γ ε α a` at `pipeState ρ u` for $\rho > 0$
and $\varepsilon \neq 0$. -/
theorem jacobianMatrix_slowSplitFlux {γ ε α a ρ u : ℝ} (hρ : 0 < ρ) (hε : ε ≠ 0) :
    jacobianMatrix (slowSplitFlux γ ε α a) (pipeState ρ u) =
      Matrix.of ![![0, α], ![-u ^ 2 + (isentropicPressureDeriv γ ρ - a) / ε ^ 2, 2 * u]] := by
  let p₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have hp₀ := p₀.hasFDerivAt (x := pipeState ρ u)
  have hp₁ := p₁.hasFDerivAt (x := pipeState ρ u)
  have hf0 := hp₁.const_mul α
  have hinv := (hasDerivAt_inv (x := pipeState ρ u 0) hρ.ne').comp_hasFDerivAt (pipeState ρ u) hp₀
  have hpr := (hasDerivAt_isentropicPressure (γ := γ) (ρ := pipeState ρ u 0) hρ).comp_hasFDerivAt
    (pipeState ρ u) hp₀
  rw [Function.comp_def] at hinv hpr
  have hf1 := ((hp₁.fun_mul hp₁).fun_mul hinv).fun_add
    ((hpr.fun_sub (hp₀.const_mul a)).const_mul (ε ^ 2)⁻¹)
  have hfun0 : (fun v ↦ slowSplitFlux γ ε α a v 0) = fun v ↦ α * p₁ v := rfl
  have hfun1 : (fun v ↦ slowSplitFlux γ ε α a v 1) = fun v ↦
      (p₁ v * p₁ v) * (p₀ v)⁻¹ + (ε ^ 2)⁻¹ * (isentropicPressure γ (p₀ v) - a * p₀ v) := by
    funext v; simp only [slowSplitFlux_one, p₀, p₁, ContinuousLinearMap.proj_apply]; ring
  ext i j; rw [jacobianMatrix_apply]; fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, hfun0, hf0.fderiv]; simp [p₁]
  · simp only [Fin.zero_eta, Fin.mk_one, hfun0, hf0.fderiv]; simp [p₁]
  · simp only [Fin.mk_one, Fin.zero_eta, hfun1, hf1.fderiv]
    simp only [add_apply, smul_apply, sub_apply, p₀, p₁, ContinuousLinearMap.proj_apply,
      pipeState_zero, pipeState_one, Pi.single_eq_same,
      Pi.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide), smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp [hρ.ne', hε]; ring
  · simp only [Fin.mk_one, hfun1, hf1.fderiv]
    simp only [add_apply, smul_apply, sub_apply, p₀, p₁, ContinuousLinearMap.proj_apply,
      pipeState_zero, pipeState_one, Pi.single_eq_same,
      Pi.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide), smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp [hρ.ne']; ring

/-- Exact Fréchet Jacobian matrix of `eulerFlux γ ε` at `pipeState ρ u` for $\rho > 0$ and
$\varepsilon \neq 0$. -/
theorem jacobianMatrix_eulerFlux {γ ε ρ u : ℝ} (hρ : 0 < ρ) (hε : ε ≠ 0) :
    jacobianMatrix (eulerFlux γ ε) (pipeState ρ u) =
      Matrix.of ![![0, 1], ![-u ^ 2 + isentropicPressureDeriv γ ρ / ε ^ 2, 2 * u]] := by
  rw [← slowSplitFlux_one_zero, jacobianMatrix_slowSplitFlux hρ hε, sub_zero]

/-- Identification of $u - c_\varepsilon(\rho)$ with `ConservationLaw.charSpeedOne`. -/
theorem charSpeedOne_scaled_eq {γ ε ρ u : ℝ} (hε : 0 < ε) :
    ConservationLaw.charSpeedOne (fun r ↦ isentropicPressureDeriv γ r / ε ^ 2) ρ u =
      u - isentropicSoundSpeed γ ε ρ := by
  rw [ConservationLaw.charSpeedOne_def, ConservationLaw.soundSpeed_def, isentropicSoundSpeed_def,
    ConservationLaw.soundSpeed_def, Real.sqrt_div' _ (sq_nonneg ε), Real.sqrt_sq hε.le]

/-- Identification of $u + c_\varepsilon(\rho)$ with `ConservationLaw.charSpeedThree`. -/
theorem charSpeedThree_scaled_eq {γ ε ρ u : ℝ} (hε : 0 < ε) :
    ConservationLaw.charSpeedThree (fun r ↦ isentropicPressureDeriv γ r / ε ^ 2) ρ u =
      u + isentropicSoundSpeed γ ε ρ := by
  rw [ConservationLaw.charSpeedThree_def, ConservationLaw.soundSpeed_def, isentropicSoundSpeed_def,
    ConservationLaw.soundSpeed_def, Real.sqrt_div' _ (sq_nonneg ε), Real.sqrt_sq hε.le]

private lemma isRightEigenpair_eulerFlux_of_sq {γ ε ρ u lam : ℝ} (hρ : 0 < ρ) (hε : ε ≠ 0)
    (hsq : (lam - u) ^ 2 = isentropicPressureDeriv γ ρ / ε ^ 2) :
    IsRightEigenpair (jacobianMatrix (eulerFlux γ ε) (pipeState ρ u)) lam ![1, lam] ∧
      (![1, lam] : Fin 2 → ℝ) ≠ 0 := by
  refine ⟨?_, fun h ↦ one_ne_zero (congrFun h 0)⟩
  rw [isRightEigenpair_iff, jacobianMatrix_eulerFlux hρ hε]; ext i; fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp only [Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
    linear_combination -hsq + (by ring :
      (-u ^ 2 + isentropicPressureDeriv γ ρ / ε ^ 2) * 1 + 2 * u * lam - lam * lam =
        isentropicPressureDeriv γ ρ / ε ^ 2 - (lam - u) ^ 2)

/-- Right eigenpair of `jacobianMatrix (eulerFlux γ ε) (pipeState ρ u)` for
$u - c_\varepsilon(\rho)$. -/
theorem isRightEigenpair_eulerFlux_minus {γ ε ρ u : ℝ} (hγ : 0 ≤ γ) (hρ : 0 < ρ) (hε : ε ≠ 0) :
    IsRightEigenpair (jacobianMatrix (eulerFlux γ ε) (pipeState ρ u))
      (u - isentropicSoundSpeed γ ε ρ) ![1, u - isentropicSoundSpeed γ ε ρ] ∧
      (![1, u - isentropicSoundSpeed γ ε ρ] : Fin 2 → ℝ) ≠ 0 :=
  isRightEigenpair_eulerFlux_of_sq hρ hε
    (by linear_combination sq_isentropicSoundSpeed (ε := ε) hγ hρ.le)

/-- Right eigenpair of `jacobianMatrix (eulerFlux γ ε) (pipeState ρ u)` for
$u + c_\varepsilon(\rho)$. -/
theorem isRightEigenpair_eulerFlux_plus {γ ε ρ u : ℝ} (hγ : 0 ≤ γ) (hρ : 0 < ρ) (hε : ε ≠ 0) :
    IsRightEigenpair (jacobianMatrix (eulerFlux γ ε) (pipeState ρ u))
      (u + isentropicSoundSpeed γ ε ρ) ![1, u + isentropicSoundSpeed γ ε ρ] ∧
      (![1, u + isentropicSoundSpeed γ ε ρ] : Fin 2 → ℝ) ≠ 0 :=
  isRightEigenpair_eulerFlux_of_sq hρ hε
    (by linear_combination sq_isentropicSoundSpeed (ε := ε) hγ hρ.le)

/-- Pointwise strict hyperbolicity of `jacobianMatrix (eulerFlux γ ε) (pipeState ρ u)`. -/
theorem isStrictlyHyperbolicAt_eulerFlux {γ ε ρ u : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (hρ : 0 < ρ) :
    let c := isentropicSoundSpeed γ ε ρ
    IsStrictlyHyperbolicAt (jacobianMatrix (eulerFlux γ ε) (pipeState ρ u)) ![u - c, u + c]
      ![![(u + c) / (2 * c), -1 / (2 * c)], ![-(u - c) / (2 * c), 1 / (2 * c)]]
      ![![1, u - c], ![1, u + c]] := by
  intro c; have hc : 0 < c := isentropicSoundSpeed_pos hγ hε hρ
  have hcsq : c ^ 2 = isentropicPressureDeriv γ ρ / ε ^ 2 := sq_isentropicSoundSpeed hγ.le hρ.le
  refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢; linarith,
    fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [isLeftEigenpair_iff, jacobianMatrix_eulerFlux hρ hε.ne', ← hcsq]
    ext j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul] <;>
      (field_simp [hc.ne']; ring)
  · fin_cases i
    · exact (isRightEigenpair_eulerFlux_minus hγ.le hρ hε.ne').1
    · exact (isRightEigenpair_eulerFlux_plus hγ.le hρ hε.ne').1
  · fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;> (field_simp [hc.ne']; ring)

/-- Explicit CFL step bound $\Delta t_{\mathrm{ex}} =
\nu \Delta x / (u_{\max} + c_{\max} / \varepsilon)$. -/
def explicitCflStep (ν dx uMax cMax ε : ℝ) : ℝ := cflTimeStep ν dx (uMax + cMax / ε)

theorem explicitCflStep_def (ν dx uMax cMax ε : ℝ) :
    explicitCflStep ν dx uMax cMax ε = cflTimeStep ν dx (uMax + cMax / ε) := rfl

/-- Explicit quotient formula for `explicitCflStep`. -/
theorem explicitCflStep_eq_div (ν dx uMax cMax ε : ℝ) :
    explicitCflStep ν dx uMax cMax ε = ν * dx / (uMax + cMax / ε) :=
  cflTimeStep_def ν dx (uMax + cMax / ε)

/-- `explicitCflStep` satisfies `SatisfiesCFLCondition` for $0 < \nu \le 1$, $\Delta x > 0$,
$u_{\max} \ge 0$, $c_{\max} > 0$, and $\varepsilon > 0$. -/
theorem satisfiesCFLCondition_explicitCflStep {ν dx uMax cMax ε : ℝ}
    (hν : 0 < ν) (hν1 : ν ≤ 1) (hdx : 0 < dx) (hu : 0 ≤ uMax) (hc : 0 < cMax) (hε : 0 < ε) :
    SatisfiesCFLCondition (explicitCflStep ν dx uMax cMax ε) dx (uMax + cMax / ε) ν :=
  satisfiesCFLCondition_cflTimeStep hν hν1 hdx (add_pos_of_nonneg_of_pos hu (div_pos hc hε))

/-- Stiff $\mathcal{O}(\varepsilon \Delta x)$ upper bound
$\Delta t_{\mathrm{ex}} \le (\nu \Delta x / c_{\max}) \varepsilon$. -/
theorem explicitCflStep_le_const_mul_eps {ν dx uMax cMax ε : ℝ}
    (hν : 0 ≤ ν) (hdx : 0 ≤ dx) (hu : 0 ≤ uMax) (hc : 0 < cMax) (hε : 0 < ε) :
    explicitCflStep ν dx uMax cMax ε ≤ (ν * dx / cMax) * ε := by
  rw [explicitCflStep_eq_div]
  calc ν * dx / (uMax + cMax / ε)
    _ ≤ ν * dx / (cMax / ε) :=
        div_le_div_of_nonneg_left (mul_nonneg hν hdx) (div_pos hc hε) (le_add_of_nonneg_left hu)
    _ = (ν * dx / cMax) * ε := by field_simp [hc.ne', hε.ne']

/-- Wave-speed discriminant $(1 - \alpha) u^2 + \alpha (p' - a) / \varepsilon^2$ of the slow split
subsystem. -/
def slowWaveDiscriminant (ε α a pDeriv u : ℝ) : ℝ :=
  (1 - α) * u ^ 2 + α * (pDeriv - a) / ε ^ 2

theorem slowWaveDiscriminant_def (ε α a pDeriv u : ℝ) :
    slowWaveDiscriminant ε α a pDeriv u = (1 - α) * u ^ 2 + α * (pDeriv - a) / ε ^ 2 := rfl

/-- Lower wave speed $\widetilde{\lambda}_- = u - \sqrt{\Delta_{\mathrm{slow}}}$. -/
def slowEigenvalueMinus (ε α a pDeriv u : ℝ) : ℝ :=
  u - Real.sqrt (slowWaveDiscriminant ε α a pDeriv u)

theorem slowEigenvalueMinus_def (ε α a pDeriv u : ℝ) :
    slowEigenvalueMinus ε α a pDeriv u = u - Real.sqrt (slowWaveDiscriminant ε α a pDeriv u) := rfl

/-- Upper wave speed $\widetilde{\lambda}_+ = u + \sqrt{\Delta_{\mathrm{slow}}}$. -/
def slowEigenvaluePlus (ε α a pDeriv u : ℝ) : ℝ :=
  u + Real.sqrt (slowWaveDiscriminant ε α a pDeriv u)

theorem slowEigenvaluePlus_def (ε α a pDeriv u : ℝ) :
    slowEigenvaluePlus ε α a pDeriv u = u + Real.sqrt (slowWaveDiscriminant ε α a pDeriv u) := rfl

/-- Characteristic polynomial of `jacobianMatrix (slowSplitFlux γ ε α a) (pipeState ρ u)`. -/
theorem det_sub_jacobianMatrix_slowSplitFlux {γ ε α a ρ u lam : ℝ} (hρ : 0 < ρ) (hε : ε ≠ 0) :
    (lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      jacobianMatrix (slowSplitFlux γ ε α a) (pipeState ρ u)).det =
      (lam - u) ^ 2 - slowWaveDiscriminant ε α a (isentropicPressureDeriv γ ρ) u := by
  rw [jacobianMatrix_slowSplitFlux hρ hε, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), smul_eq_mul, mul_one, mul_zero,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, slowWaveDiscriminant_def]; ring

/-- Quadratic characteristic identity $(\widetilde{\lambda}_\mp - u)^2 = \Delta_{\mathrm{slow}}$. -/
theorem sq_slowEigenvalue_sub {ε α a pDeriv u : ℝ} (hΔ : 0 ≤ slowWaveDiscriminant ε α a pDeriv u) :
    (slowEigenvalueMinus ε α a pDeriv u - u) ^ 2 = slowWaveDiscriminant ε α a pDeriv u ∧
      (slowEigenvaluePlus ε α a pDeriv u - u) ^ 2 = slowWaveDiscriminant ε α a pDeriv u := by
  rw [slowEigenvalueMinus_def, slowEigenvaluePlus_def]
  have hsq := Real.sq_sqrt hΔ; exact ⟨by linear_combination hsq, by linear_combination hsq⟩

private lemma isRightEigenpair_slowSplitFlux_of_sq {γ ε α a ρ u lam : ℝ} (hρ : 0 < ρ) (hε : ε ≠ 0)
    (hsq : (lam - u) ^ 2 = slowWaveDiscriminant ε α a (isentropicPressureDeriv γ ρ) u) :
    IsRightEigenpair (jacobianMatrix (slowSplitFlux γ ε α a) (pipeState ρ u)) lam ![α, lam] ∧
      (α ≠ 0 → (![α, lam] : Fin 2 → ℝ) ≠ 0) := by
  refine ⟨?_, fun hα h ↦ hα (congrFun h 0)⟩
  rw [isRightEigenpair_iff, jacobianMatrix_slowSplitFlux hρ hε]; ext i; fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  · simp only [Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
    rw [slowWaveDiscriminant_def] at hsq
    linear_combination -hsq + (by ring :
      (-u ^ 2 + (isentropicPressureDeriv γ ρ - a) / ε ^ 2) * α + 2 * u * lam - lam * lam =
        (1 - α) * u ^ 2 + α * (isentropicPressureDeriv γ ρ - a) / ε ^ 2 - (lam - u) ^ 2)

/-- Right eigenpair of `jacobianMatrix (slowSplitFlux γ ε α a) (pipeState ρ u)` for
`slowEigenvalueMinus` when $\Delta_{\mathrm{slow}} \ge 0$. -/
theorem isRightEigenpair_slowSplitFlux_minus {γ ε α a ρ u : ℝ} (hρ : 0 < ρ) (hε : ε ≠ 0)
    (hΔ : 0 ≤ slowWaveDiscriminant ε α a (isentropicPressureDeriv γ ρ) u) :
    let lam := slowEigenvalueMinus ε α a (isentropicPressureDeriv γ ρ) u
    IsRightEigenpair (jacobianMatrix (slowSplitFlux γ ε α a) (pipeState ρ u)) lam ![α, lam] ∧
      (α ≠ 0 → (![α, lam] : Fin 2 → ℝ) ≠ 0) :=
  isRightEigenpair_slowSplitFlux_of_sq hρ hε (sq_slowEigenvalue_sub hΔ).1

/-- Right eigenpair of `jacobianMatrix (slowSplitFlux γ ε α a) (pipeState ρ u)` for
`slowEigenvaluePlus` when $\Delta_{\mathrm{slow}} \ge 0$. -/
theorem isRightEigenpair_slowSplitFlux_plus {γ ε α a ρ u : ℝ} (hρ : 0 < ρ) (hε : ε ≠ 0)
    (hΔ : 0 ≤ slowWaveDiscriminant ε α a (isentropicPressureDeriv γ ρ) u) :
    let lam := slowEigenvaluePlus ε α a (isentropicPressureDeriv γ ρ) u
    IsRightEigenpair (jacobianMatrix (slowSplitFlux γ ε α a) (pipeState ρ u)) lam ![α, lam] ∧
      (α ≠ 0 → (![α, lam] : Fin 2 → ℝ) ≠ 0) :=
  isRightEigenpair_slowSplitFlux_of_sq hρ hε (sq_slowEigenvalue_sub hΔ).2

/-- Nonnegativity of `slowWaveDiscriminant` under $\alpha = \varepsilon^b$ ($b \ge 2$,
$\varepsilon \in (0, 1]$, $a \le p'(\rho)$). -/
theorem slowWaveDiscriminant_nonneg_of_ap {γ ε b a ρ u : ℝ} (hε : ε ∈ Ioc 0 1) (hb : 2 ≤ b)
    (ha : a ≤ isentropicPressureDeriv γ ρ) :
    0 ≤ slowWaveDiscriminant ε (ε ^ b) a (isentropicPressureDeriv γ ρ) u := by
  rw [slowWaveDiscriminant_def]
  have hα_le : ε ^ b ≤ 1 := Real.rpow_le_one hε.1.le hε.2 (by linarith)
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hα_le) (sq_nonneg u))
    (div_nonneg (mul_nonneg (Real.rpow_nonneg hε.1.le b) (sub_nonneg.mpr ha)) (sq_nonneg ε))

private lemma slowWaveDiscriminant_le_uniform {ε b a pDeriv u : ℝ} (hε : ε ∈ Ioc 0 1) (hb : 2 ≤ b)
    (ha : a ≤ pDeriv) : slowWaveDiscriminant ε (ε ^ b) a pDeriv u ≤ u ^ 2 + (pDeriv - a) := by
  rw [slowWaveDiscriminant_def]
  have h1 : (1 - ε ^ b) * u ^ 2 ≤ u ^ 2 := by nlinarith [Real.rpow_nonneg hε.1.le b, sq_nonneg u]
  have h2 : ε ^ b * (pDeriv - a) / ε ^ 2 ≤ pDeriv - a := by
    rw [mul_div_right_comm, ← Real.rpow_two ε, ← Real.rpow_sub hε.1]
    nlinarith [Real.rpow_le_one hε.1.le hε.2 (sub_nonneg.mpr hb), sub_nonneg.mpr ha]
  linarith

/-- Uniform $\varepsilon$-independent bound on `slowEigenvaluePlus` for $\alpha = \varepsilon^b$
($b \ge 2$, $\varepsilon \in (0, 1]$, $a \le p'(\rho)$). -/
theorem abs_slowEigenvaluePlus_le_uniform {γ ε b a ρ u : ℝ} (hε : ε ∈ Ioc 0 1) (hb : 2 ≤ b)
    (ha : a ≤ isentropicPressureDeriv γ ρ) :
    |slowEigenvaluePlus ε (ε ^ b) a (isentropicPressureDeriv γ ρ) u| ≤
      |u| + Real.sqrt (u ^ 2 + (isentropicPressureDeriv γ ρ - a)) := by
  rw [slowEigenvaluePlus_def]
  have hsqrt := Real.sqrt_le_sqrt (slowWaveDiscriminant_le_uniform (u := u) hε hb ha)
  have htr := abs_add_le u (Real.sqrt (slowWaveDiscriminant ε (ε ^ b) a
    (isentropicPressureDeriv γ ρ) u))
  rw [abs_of_nonneg (Real.sqrt_nonneg _)] at htr; linarith

/-- Uniform $\varepsilon$-independent bound on `slowEigenvalueMinus` for $\alpha = \varepsilon^b$
($b \ge 2$, $\varepsilon \in (0, 1]$, $a \le p'(\rho)$). -/
theorem abs_slowEigenvalueMinus_le_uniform {γ ε b a ρ u : ℝ} (hε : ε ∈ Ioc 0 1) (hb : 2 ≤ b)
    (ha : a ≤ isentropicPressureDeriv γ ρ) :
    |slowEigenvalueMinus ε (ε ^ b) a (isentropicPressureDeriv γ ρ) u| ≤
      |u| + Real.sqrt (u ^ 2 + (isentropicPressureDeriv γ ρ - a)) := by
  rw [slowEigenvalueMinus_def, sub_eq_add_neg]
  have hsqrt := Real.sqrt_le_sqrt (slowWaveDiscriminant_le_uniform (u := u) hε hb ha)
  have htr := abs_add_le u (-Real.sqrt (slowWaveDiscriminant ε (ε ^ b) a
    (isentropicPressureDeriv γ ρ) u))
  rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)] at htr; linarith

/-- Sharpness of $b \ge 2$ when $a < p'$: for any $b < 2$,
`slowWaveDiscriminant ε (ε ^ b) a pDeriv u` diverges to $+\infty$ as $\varepsilon \to 0^+$. -/
theorem tendsto_slowWaveDiscriminant_atTop_of_lt_two {b a pDeriv u : ℝ} (hb : b < 2)
    (ha : a < pDeriv) : Tendsto (fun ε : ℝ ↦ slowWaveDiscriminant ε (ε ^ b) a pDeriv u)
      (nhdsWithin 0 (Ioi 0)) atTop := by
  have hdiff : 0 < pDeriv - a := sub_pos.mpr ha
  rcases le_or_gt 0 b with hb0 | hb_neg
  · have hpow :=
      Filter.Tendsto.const_mul_atTop hdiff (tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hb))
    refine Filter.tendsto_atTop_mono' _ ?_ hpow
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iic_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with ε hε hε1
    rw [slowWaveDiscriminant_def]
    have h1 : 0 ≤ (1 - ε ^ b) * u ^ 2 :=
      mul_nonneg (sub_nonneg.mpr (Real.rpow_le_one (Set.mem_Ioi.mp hε).le hε1 hb0)) (sq_nonneg u)
    have hratio : ε ^ b * (pDeriv - a) / ε ^ 2 = (pDeriv - a) * ε ^ (b - 2) := by
      rw [mul_div_right_comm, ← Real.rpow_two ε, ← Real.rpow_sub (Set.mem_Ioi.mp hε), mul_comm]
    linarith
  · have hpow := Filter.Tendsto.const_mul_atTop hdiff
      (tendsto_rpow_neg_nhdsGT_zero (by norm_num : (-2 : ℝ) < 0))
    refine Filter.tendsto_atTop_mono' _ ?_ hpow
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iic_mem_nhds (zero_lt_one : (0 : ℝ) < 1)),
      hpow.eventually (eventually_ge_atTop (u ^ 2))] with ε hε hε1 hge
    have hε_pos : 0 < ε := Set.mem_Ioi.mp hε
    have hle := Real.rpow_le_one hε_pos.le hε1 (neg_nonneg.mpr hb_neg.le)
    rw [Real.rpow_neg hε_pos.le] at hle
    have hα_ge : 1 ≤ ε ^ b := (inv_le_one₀ (Real.rpow_pos_of_pos hε_pos b)).mp hle
    have hinv2 : (pDeriv - a) / ε ^ 2 = (pDeriv - a) * ε ^ (-2 : ℝ) := by
      rw [div_eq_mul_inv, ← Real.rpow_two ε, ← Real.rpow_neg hε_pos.le]
    have hdecomp : slowWaveDiscriminant ε (ε ^ b) a pDeriv u =
        u ^ 2 + ε ^ b * ((pDeriv - a) * ε ^ (-2 : ℝ) - u ^ 2) := by
      rw [slowWaveDiscriminant_def, ← hinv2]; ring
    rw [hdecomp]; nlinarith

end FluxSplitting

end ConservationLaw.PipeNetwork
