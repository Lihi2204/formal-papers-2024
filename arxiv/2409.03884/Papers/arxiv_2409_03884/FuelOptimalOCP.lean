module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Praveen Jawaharlal Ayyanathan, Ehsan
   Taheri, "Time-Triggered Reduced Desensitization Formulation For Solving Optimal Control
   Problems", arXiv:2409.03884, https://arxiv.org/abs/2409.03884. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Sensitive Fixed-Time Fuel-Optimal Trajectory Optimization

Formalization of Section 2 of Praveen Jawaharlal Ayyanathan and Ehsan
Taheri, *"Time-Triggered Reduced Desensitization Formulation For Solving Optimal Control Problems"*
(`arXiv:2409.03884`):

- Effective exhaust velocity `c = I_{\mathrm{sp}} g_0` (`exhaustVelocity`) and control acceleration
  `\Delta_c = (T / m)\,\delta\,\hat{u}` (`controlAccel`, `norm_controlAccel`).
- Control-affine 6D state and propellant-mass dynamics `\eqref{eq:EOM}` (`stateRhs`, `massRhs`),
  fixed-time fuel-optimal cost functional `J = -m(t_f)` `\eqref{eq:costfuncTPBVP}`
  (`fuelOptimalCost`), piecewise-`C¹` admissible fuel-optimal trajectories
  (`IsFuelOptimalTrajectory`), and the Tsiolkovsky propellant depletion identity
  (`mass_sub_eq_neg_mul_integral_throttle`).
- Optimal control Hamiltonian (`fuelOptimalHamiltonian`, `fuelOptimalHamiltonian_eq`), thrust
  switching function `S` (`thrustSwitchingFun`), Lawden's primer vector `\hat{u}^*`
  (`primerSteering`, `norm_primerSteering`), bang-off throttle logic `\delta^*`
  (`extremalThrottle`), pointwise Hamiltonian minimization over unit steering vectors and `[0, 1]`
  throttle (`isMinOn_fuelOptimalHamiltonian_steering`, `fuelOptimalHamiltonian_at_primerSteering`,
  `isMinOn_fuelOptimalHamiltonian_throttle`, `isMinOn_fuelOptimalHamiltonian_throttle_of_pos`,
  `isMinOn_fuelOptimalHamiltonian_throttle_of_neg`, `isMinOn_fuelOptimalHamiltonian`), and the mass
  partial derivative for `\dot{\lambda}_m = -\partial H / \partial m`
  (`hasDerivAt_fuelOptimalHamiltonian_mass`).
- Two-point boundary-value problem (TPBVP) terminal residual `\Psi` `\eqref{eq:bcTPBVP}`
  (`tpbvpResidual`, `tpbvpResidual_eq_zero_iff`).
- Mangasarian–Pontryagin global sufficiency bridge
  (`fuelOptimalCost_le_of_pontryagin_fixed_endpoint`) on the `L²` Hilbert product
  `WithLp 2 (EuclideanSpace ℝ (Fin 6) × ℝ)` with terminal cost `\Phi(x, m) = -m` and mass
  transversality `\lambda_m(t_f) = -1` via
  `Dynamics.bolzaCost_le_of_pontryagin_conic_transversality`, alongside concrete active-thrust and
  sufficiency witnesses (`fuelOptimalTrajectory_witness`, `fuelOptimalTPBVP_witness`,
  `fuelOptimalSufficiency_witness`).

## Main declarations

- `exhaustVelocity`, `controlAccel`, `norm_controlAccel`
- `stateRhs`, `massRhs`, `fuelOptimalCost`, `IsFuelOptimalTrajectory`,
  `mass_sub_eq_neg_mul_integral_throttle`
- `fuelOptimalHamiltonian`, `fuelOptimalHamiltonian_eq`, `thrustSwitchingFun`, `primerSteering`,
  `norm_primerSteering`, `extremalThrottle`, `isMinOn_fuelOptimalHamiltonian_steering`,
  `fuelOptimalHamiltonian_at_primerSteering`, `isMinOn_fuelOptimalHamiltonian_throttle`,
  `isMinOn_fuelOptimalHamiltonian_throttle_of_pos`,
  `isMinOn_fuelOptimalHamiltonian_throttle_of_neg`, `isMinOn_fuelOptimalHamiltonian`,
  `hasDerivAt_fuelOptimalHamiltonian_mass`
- `tpbvpResidual`, `tpbvpResidual_eq_zero_iff`
- `fuelOptimalCost_le_of_pontryagin_fixed_endpoint`
- `fuelOptimalTrajectory_witness`, `fuelOptimalTPBVP_witness`, `fuelOptimalSufficiency_witness`

## Source correspondence

- `MainAASCO.tex`, Section 2 (`\label{sec:sensitive}`, lines
  102–145): Equations `\eqref{eq:costfuncTPBVP}`–`\eqref{eq:bcTPBVP}`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set

namespace Papers.arxiv_2409_03884

/-! ### 1. Exhaust velocity and control acceleration -/

section ControlAcceleration

/-- Effective constant exhaust velocity `c = I_{\mathrm{sp}} g_0`. -/
def exhaustVelocity (Isp g₀ : ℝ) : ℝ := Isp * g₀

/-- Definitional unfolding of `exhaustVelocity`. -/
lemma exhaustVelocity_def (Isp g₀ : ℝ) : exhaustVelocity Isp g₀ = Isp * g₀ := rfl

/-- Pointwise evaluation of `exhaustVelocity`. -/
@[simp, grind =]
lemma exhaustVelocity_apply (Isp g₀ : ℝ) : exhaustVelocity Isp g₀ = Isp * g₀ := rfl

/-- Control acceleration vector `\Delta_c = (T / m)\,\delta\,\hat{u}` in `ℝ³`. -/
noncomputable def controlAccel (T m δ : ℝ) (uHat : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  ((T / m) * δ) • uHat

/-- Definitional unfolding of `controlAccel`. -/
lemma controlAccel_def (T m δ : ℝ) (uHat : EuclideanSpace ℝ (Fin 3)) :
    controlAccel T m δ uHat = ((T / m) * δ) • uHat := rfl

/-- Pointwise evaluation of `controlAccel`. -/
@[simp, grind =]
lemma controlAccel_apply (T m δ : ℝ) (uHat : EuclideanSpace ℝ (Fin 3)) :
    controlAccel T m δ uHat = ((T / m) * δ) • uHat := rfl

/-- Euclidean norm of the control acceleration `\Delta_c = (T / m)\,\delta\,\hat{u}` when
`0 ≤ T`, `0 < m`, `0 ≤ δ`, and `‖\hat{u}‖ = 1`. -/
theorem norm_controlAccel {T m δ : ℝ} {uHat : EuclideanSpace ℝ (Fin 3)}
    (hT : 0 ≤ T) (hm : 0 < m) (hδ : 0 ≤ δ) (hu : ‖uHat‖ = 1) :
    ‖controlAccel T m δ uHat‖ = (T / m) * δ := by
  rw [controlAccel_apply, norm_smul, hu, mul_one,
    Real.norm_of_nonneg (mul_nonneg (div_nonneg hT hm.le) hδ)]

end ControlAcceleration

/-! ### 2. Control-affine spacecraft dynamics and Tsiolkovsky mass depletion -/

section SpacecraftDynamics

/-- Right-hand side of the control-affine 6D spacecraft state equation
`\dot{x} = A(x, t) + \mathbb{B}(x, t)\,\Delta_c`. -/
noncomputable def stateRhs
    (A : EuclideanSpace ℝ (Fin 6) → ℝ → EuclideanSpace ℝ (Fin 6))
    (B : EuclideanSpace ℝ (Fin 6) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    (T : ℝ) (x : EuclideanSpace ℝ (Fin 6)) (m δ : ℝ)
    (uHat : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 6) :=
  A x t + Matrix.toEuclideanLin (B x t) (controlAccel T m δ uHat)

/-- Definitional unfolding of `stateRhs`. -/
lemma stateRhs_def
    (A : EuclideanSpace ℝ (Fin 6) → ℝ → EuclideanSpace ℝ (Fin 6))
    (B : EuclideanSpace ℝ (Fin 6) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    (T : ℝ) (x : EuclideanSpace ℝ (Fin 6)) (m δ : ℝ)
    (uHat : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    stateRhs A B T x m δ uHat t =
      A x t + Matrix.toEuclideanLin (B x t) (controlAccel T m δ uHat) := rfl

/-- Pointwise evaluation of `stateRhs`. -/
@[simp, grind =]
lemma stateRhs_apply
    (A : EuclideanSpace ℝ (Fin 6) → ℝ → EuclideanSpace ℝ (Fin 6))
    (B : EuclideanSpace ℝ (Fin 6) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    (T : ℝ) (x : EuclideanSpace ℝ (Fin 6)) (m δ : ℝ)
    (uHat : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    stateRhs A B T x m δ uHat t =
      A x t + Matrix.toEuclideanLin (B x t) (controlAccel T m δ uHat) := rfl

/-- Right-hand side of the propellant mass-flow equation `\dot{m} = -(T / c)\,\delta`. -/
noncomputable def massRhs (T c δ : ℝ) : ℝ := -(T / c) * δ

/-- Definitional unfolding of `massRhs`. -/
lemma massRhs_def (T c δ : ℝ) : massRhs T c δ = -(T / c) * δ := rfl

/-- Pointwise evaluation of `massRhs`. -/
@[simp, grind =]
lemma massRhs_apply (T c δ : ℝ) : massRhs T c δ = -(T / c) * δ := rfl

/-- Fixed-time fuel-optimal objective functional `J = -m(t_f)`. -/
def fuelOptimalCost (m : ℝ → ℝ) (tf : ℝ) : ℝ := -m tf

/-- Definitional unfolding of `fuelOptimalCost`. -/
lemma fuelOptimalCost_def (m : ℝ → ℝ) (tf : ℝ) : fuelOptimalCost m tf = -m tf := rfl

/-- Pointwise evaluation of `fuelOptimalCost`. -/
@[simp, grind =]
lemma fuelOptimalCost_apply (m : ℝ → ℝ) (tf : ℝ) : fuelOptimalCost m tf = -m tf := rfl

/-- Admissible piecewise-`C¹` fixed-time fuel-optimal rendezvous trajectory `(x, m, δ, \hat{u})`
on `[t₀, t_f]`: `x` and `m` are piecewise-`C¹` on `[t₀, t_f]`, `m(t) > 0`, `δ(t) ∈ [0, 1]`,
`‖\hat{u}(t)‖ = 1`, `(x, m)` satisfies the control-affine ODEs off a finite breakpoint set, and
`x(t₀) = x₀`, `x(t_f) = x_T`. -/
def IsFuelOptimalTrajectory
    (A : EuclideanSpace ℝ (Fin 6) → ℝ → EuclideanSpace ℝ (Fin 6))
    (B : EuclideanSpace ℝ (Fin 6) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    (T c t₀ tf : ℝ) (x₀ xT : EuclideanSpace ℝ (Fin 6))
    (x : ℝ → EuclideanSpace ℝ (Fin 6)) (m δ : ℝ → ℝ)
    (uHat : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  TauCeti.IsPiecewiseC1On x t₀ tf ∧
    TauCeti.IsPiecewiseC1On m t₀ tf ∧
    (∀ t ∈ Set.Icc t₀ tf, 0 < m t) ∧
    (∀ t ∈ Set.Icc t₀ tf, δ t ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ t ∈ Set.Icc t₀ tf, ‖uHat t‖ = 1) ∧
    (∃ F : Finset ℝ, ∀ t ∈ Set.Ioo t₀ tf \ (F : Set ℝ),
      HasDerivAt x (stateRhs A B T (x t) (m t) (δ t) (uHat t) t) t ∧
        HasDerivAt m (massRhs T c (δ t)) t) ∧
    x t₀ = x₀ ∧
    x tf = xT

/-- Definitional unfolding of `IsFuelOptimalTrajectory`. -/
lemma isFuelOptimalTrajectory_def
    (A : EuclideanSpace ℝ (Fin 6) → ℝ → EuclideanSpace ℝ (Fin 6))
    (B : EuclideanSpace ℝ (Fin 6) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    (T c t₀ tf : ℝ) (x₀ xT : EuclideanSpace ℝ (Fin 6))
    (x : ℝ → EuclideanSpace ℝ (Fin 6)) (m δ : ℝ → ℝ)
    (uHat : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsFuelOptimalTrajectory A B T c t₀ tf x₀ xT x m δ uHat =
      (TauCeti.IsPiecewiseC1On x t₀ tf ∧
        TauCeti.IsPiecewiseC1On m t₀ tf ∧
        (∀ t ∈ Set.Icc t₀ tf, 0 < m t) ∧
        (∀ t ∈ Set.Icc t₀ tf, δ t ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ t ∈ Set.Icc t₀ tf, ‖uHat t‖ = 1) ∧
        (∃ F : Finset ℝ, ∀ t ∈ Set.Ioo t₀ tf \ (F : Set ℝ),
          HasDerivAt x (stateRhs A B T (x t) (m t) (δ t) (uHat t) t) t ∧
            HasDerivAt m (massRhs T c (δ t)) t) ∧
        x t₀ = x₀ ∧
        x tf = xT) := rfl

/-- Unfolding equivalence for `IsFuelOptimalTrajectory`. -/
@[simp, grind =]
lemma isFuelOptimalTrajectory_iff
    {A : EuclideanSpace ℝ (Fin 6) → ℝ → EuclideanSpace ℝ (Fin 6)}
    {B : EuclideanSpace ℝ (Fin 6) → ℝ → Matrix (Fin 6) (Fin 3) ℝ}
    {T c t₀ tf : ℝ} {x₀ xT : EuclideanSpace ℝ (Fin 6)}
    {x : ℝ → EuclideanSpace ℝ (Fin 6)} {m δ : ℝ → ℝ}
    {uHat : ℝ → EuclideanSpace ℝ (Fin 3)} :
    IsFuelOptimalTrajectory A B T c t₀ tf x₀ xT x m δ uHat ↔
      TauCeti.IsPiecewiseC1On x t₀ tf ∧
        TauCeti.IsPiecewiseC1On m t₀ tf ∧
        (∀ t ∈ Set.Icc t₀ tf, 0 < m t) ∧
        (∀ t ∈ Set.Icc t₀ tf, δ t ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ t ∈ Set.Icc t₀ tf, ‖uHat t‖ = 1) ∧
        (∃ F : Finset ℝ, ∀ t ∈ Set.Ioo t₀ tf \ (F : Set ℝ),
          HasDerivAt x (stateRhs A B T (x t) (m t) (δ t) (uHat t) t) t ∧
            HasDerivAt m (massRhs T c (δ t)) t) ∧
        x t₀ = x₀ ∧
        x tf = xT := Iff.rfl

/-- **Tsiolkovsky propellant depletion identity.** Along any admissible fuel-optimal trajectory on
`[t₀, t_f]` (`t₀ ≤ t_f`), the net mass change equals `-(T / c) ∫_{t₀}^{t_f} δ(t)\,dt`. -/
theorem mass_sub_eq_neg_mul_integral_throttle
    {A : EuclideanSpace ℝ (Fin 6) → ℝ → EuclideanSpace ℝ (Fin 6)}
    {B : EuclideanSpace ℝ (Fin 6) → ℝ → Matrix (Fin 6) (Fin 3) ℝ}
    {T c t₀ tf : ℝ} {x₀ xT : EuclideanSpace ℝ (Fin 6)}
    {x : ℝ → EuclideanSpace ℝ (Fin 6)} {m δ : ℝ → ℝ}
    {uHat : ℝ → EuclideanSpace ℝ (Fin 3)}
    (ht : t₀ ≤ tf)
    (hx : IsFuelOptimalTrajectory A B T c t₀ tf x₀ xT x m δ uHat) :
    m tf - m t₀ = -(T / c) * ∫ t in t₀..tf, δ t := by
  classical
  obtain ⟨-, hm_pw, -, -, -, ⟨F, hode⟩, -, -⟩ := isFuelOptimalTrajectory_iff.mp hx
  have hm_int : IntervalIntegrable (fun t ↦ massRhs T c (δ t)) volume t₀ tf := by
    refine hm_pw.intervalIntegrable_deriv.congr_ae ?_
    rw [uIoc_of_le ht]
    refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
    have hnot_F : ∀ᵐ t ∂volume, t ∉ (insert tf F : Finset ℝ) := by
      rw [ae_iff]
      simpa only [not_not, ← Finset.mem_coe, ofPred_mem_eq] using
        (insert tf F).finite_toSet.measure_zero volume
    filter_upwards [hnot_F] with t ht_mem ht_Ioc
    have ht_Ioo : t ∈ Ioo t₀ tf :=
      ⟨ht_Ioc.1, ht_Ioc.2.lt_of_ne fun h_eq ↦ ht_mem (Finset.mem_insert.mpr (.inl h_eq))⟩
    have ht_F : t ∉ (F : Set ℝ) := fun hmem ↦ ht_mem (Finset.mem_insert.mpr (.inr hmem))
    exact (hode t ⟨ht_Ioo, ht_F⟩).2.deriv
  have hsub : ∫ t in t₀..tf, massRhs T c (δ t) = m tf - m t₀ := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := F)
      (uIcc_of_le ht ▸ hm_pw.continuousOn) (fun t hmem ↦ ?_) hm_int
    rw [min_eq_left ht, max_eq_right ht] at hmem
    exact (hode t hmem).2
  rw [← hsub]
  simp only [massRhs_apply, intervalIntegral.integral_const_mul]

end SpacecraftDynamics

/-! ### 3. Optimal control Hamiltonian, Lawden's primer vector, and switching function -/

section HamiltonianAndControls

/-- Optimal control Hamiltonian
`H = \langle \lambda_x, \dot{x} \rangle + \lambda_m \dot{m}` for the fixed-time fuel-optimal
spacecraft trajectory problem. -/
noncomputable def fuelOptimalHamiltonian
    (A : EuclideanSpace ℝ (Fin 6) → ℝ → EuclideanSpace ℝ (Fin 6))
    (B : EuclideanSpace ℝ (Fin 6) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    (T c : ℝ) (x : EuclideanSpace ℝ (Fin 6)) (m : ℝ)
    (lamX : EuclideanSpace ℝ (Fin 6)) (lamM δ : ℝ)
    (uHat : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  inner ℝ lamX (stateRhs A B T x m δ uHat t) + lamM * massRhs T c δ

/-- Definitional unfolding of `fuelOptimalHamiltonian`. -/
lemma fuelOptimalHamiltonian_def
    (A : EuclideanSpace ℝ (Fin 6) → ℝ → EuclideanSpace ℝ (Fin 6))
    (B : EuclideanSpace ℝ (Fin 6) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    (T c : ℝ) (x : EuclideanSpace ℝ (Fin 6)) (m : ℝ)
    (lamX : EuclideanSpace ℝ (Fin 6)) (lamM δ : ℝ)
    (uHat : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    fuelOptimalHamiltonian A B T c x m lamX lamM δ uHat t =
      inner ℝ lamX (stateRhs A B T x m δ uHat t) + lamM * massRhs T c δ := rfl

/-- Pointwise evaluation of `fuelOptimalHamiltonian`. -/
@[simp, grind =]
lemma fuelOptimalHamiltonian_apply
    (A : EuclideanSpace ℝ (Fin 6) → ℝ → EuclideanSpace ℝ (Fin 6))
    (B : EuclideanSpace ℝ (Fin 6) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    (T c : ℝ) (x : EuclideanSpace ℝ (Fin 6)) (m : ℝ)
    (lamX : EuclideanSpace ℝ (Fin 6)) (lamM δ : ℝ)
    (uHat : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    fuelOptimalHamiltonian A B T c x m lamX lamM δ uHat t =
      inner ℝ lamX (stateRhs A B T x m δ uHat t) + lamM * massRhs T c δ := rfl

/-- Bilinear adjoint expansion of `fuelOptimalHamiltonian` separating the drift term, the primer
inner product `\langle \mathbb{B}^\top \lambda_x, \hat{u} \rangle`, and the mass costate term. -/
theorem fuelOptimalHamiltonian_eq
    (A : EuclideanSpace ℝ (Fin 6) → ℝ → EuclideanSpace ℝ (Fin 6))
    (B : EuclideanSpace ℝ (Fin 6) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    (T c : ℝ) (x : EuclideanSpace ℝ (Fin 6)) (m : ℝ)
    (lamX : EuclideanSpace ℝ (Fin 6)) (lamM δ : ℝ)
    (uHat : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    fuelOptimalHamiltonian A B T c x m lamX lamM δ uHat t =
      inner ℝ lamX (A x t) +
        (T / m) * δ * inner ℝ ((Matrix.toEuclideanLin (B x t)).adjoint lamX) uHat -
        lamM * (T / c) * δ := by
  rw [fuelOptimalHamiltonian_apply, stateRhs_apply, controlAccel_apply, massRhs_apply,
    inner_add_right, map_smul, real_inner_smul_right, LinearMap.adjoint_inner_left]
  ring

/-- Thrust switching function `S = (c\,\|\mathbb{B}^\top \lambda_x\|) / m + \lambda_m`. -/
noncomputable def thrustSwitchingFun
    (B : EuclideanSpace ℝ (Fin 6) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin 6)) (m : ℝ)
    (lamX : EuclideanSpace ℝ (Fin 6)) (lamM t : ℝ) : ℝ :=
  (c * ‖(Matrix.toEuclideanLin (B x t)).adjoint lamX‖) / m + lamM

/-- Definitional unfolding of `thrustSwitchingFun`. -/
lemma thrustSwitchingFun_def
    (B : EuclideanSpace ℝ (Fin 6) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin 6)) (m : ℝ)
    (lamX : EuclideanSpace ℝ (Fin 6)) (lamM t : ℝ) :
    thrustSwitchingFun B c x m lamX lamM t =
      (c * ‖(Matrix.toEuclideanLin (B x t)).adjoint lamX‖) / m + lamM := rfl

/-- Pointwise evaluation of `thrustSwitchingFun`. -/
@[simp, grind =]
lemma thrustSwitchingFun_apply
    (B : EuclideanSpace ℝ (Fin 6) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin 6)) (m : ℝ)
    (lamX : EuclideanSpace ℝ (Fin 6)) (lamM t : ℝ) :
    thrustSwitchingFun B c x m lamX lamM t =
      (c * ‖(Matrix.toEuclideanLin (B x t)).adjoint lamX‖) / m + lamM := rfl

/-- Lawden's primer steering unit vector
`\hat{u}^* = -(\mathbb{B}^\top \lambda_x) / \|\mathbb{B}^\top \lambda_x\|`. -/
noncomputable def primerSteering
    (B : EuclideanSpace ℝ (Fin 6) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    (x lamX : EuclideanSpace ℝ (Fin 6)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  -(‖(Matrix.toEuclideanLin (B x t)).adjoint lamX‖⁻¹) •
    ((Matrix.toEuclideanLin (B x t)).adjoint lamX)

/-- Definitional unfolding of `primerSteering`. -/
lemma primerSteering_def
    (B : EuclideanSpace ℝ (Fin 6) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    (x lamX : EuclideanSpace ℝ (Fin 6)) (t : ℝ) :
    primerSteering B x lamX t =
      -(‖(Matrix.toEuclideanLin (B x t)).adjoint lamX‖⁻¹) •
        ((Matrix.toEuclideanLin (B x t)).adjoint lamX) := rfl

/-- Pointwise evaluation of `primerSteering`. -/
@[simp, grind =]
lemma primerSteering_apply
    (B : EuclideanSpace ℝ (Fin 6) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    (x lamX : EuclideanSpace ℝ (Fin 6)) (t : ℝ) :
    primerSteering B x lamX t =
      -(‖(Matrix.toEuclideanLin (B x t)).adjoint lamX‖⁻¹) •
        ((Matrix.toEuclideanLin (B x t)).adjoint lamX) := rfl

/-- Lawden's primer vector `\hat{u}^*` has unit Euclidean norm whenever
`\mathbb{B}(x, t)^\top \lambda_x \neq 0`. -/
theorem norm_primerSteering
    {B : EuclideanSpace ℝ (Fin 6) → ℝ → Matrix (Fin 6) (Fin 3) ℝ}
    {x lamX : EuclideanSpace ℝ (Fin 6)} {t : ℝ}
    (hB : (Matrix.toEuclideanLin (B x t)).adjoint lamX ≠ 0) :
    ‖primerSteering B x lamX t‖ = 1 := by
  let v := (Matrix.toEuclideanLin (B x t)).adjoint lamX
  change ‖(-‖v‖⁻¹) • v‖ = 1
  rw [norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hB)]

/-- Bang-off extremal throttle control `\delta^*(S)`: full throttle `1` when `S > 0`, and `0`
otherwise. -/
noncomputable def extremalThrottle (S : ℝ) : ℝ := if 0 < S then 1 else 0

/-- Definitional unfolding of `extremalThrottle`. -/
lemma extremalThrottle_def (S : ℝ) : extremalThrottle S = if 0 < S then 1 else 0 := rfl

/-- Pointwise evaluation of `extremalThrottle`. -/
@[simp, grind =]
lemma extremalThrottle_apply (S : ℝ) : extremalThrottle S = if 0 < S then 1 else 0 := rfl

/-- `extremalThrottle S` always lies in `[0, 1]`. -/
lemma extremalThrottle_mem_Icc (S : ℝ) : extremalThrottle S ∈ Set.Icc (0 : ℝ) 1 := by
  rw [extremalThrottle_apply]
  split_ifs <;> norm_num

/-- On active-thrust intervals `S > 0`, `extremalThrottle S = 1`. -/
lemma extremalThrottle_eq_one_of_pos {S : ℝ} (hS : 0 < S) : extremalThrottle S = 1 :=
  ite_eq_left hS

/-- On coasting intervals `S < 0`, `extremalThrottle S = 0`. -/
lemma extremalThrottle_eq_zero_of_neg {S : ℝ} (hS : S < 0) : extremalThrottle S = 0 :=
  ite_eq_right (not_lt.mpr hS.le)

/-- **Cauchy–Schwarz optimality of Lawden's primer vector.** For `0 ≤ T`, `0 < m`, and `0 ≤ δ`,
`primerSteering B x lamX t` minimizes
`\hat{u} \mapsto H(x, m, \lambda_x, \lambda_m, \delta, \hat{u}, t)` over all unit steering
vectors `‖\hat{u}‖ = 1`. -/
theorem isMinOn_fuelOptimalHamiltonian_steering
    {A : EuclideanSpace ℝ (Fin 6) → ℝ → EuclideanSpace ℝ (Fin 6)}
    {B : EuclideanSpace ℝ (Fin 6) → ℝ → Matrix (Fin 6) (Fin 3) ℝ}
    {T c : ℝ} {x : EuclideanSpace ℝ (Fin 6)} {m : ℝ}
    {lamX : EuclideanSpace ℝ (Fin 6)} {lamM δ t : ℝ}
    (hT : 0 ≤ T) (hm : 0 < m) (hδ : 0 ≤ δ) :
    IsMinOn (fun uHat ↦ fuelOptimalHamiltonian A B T c x m lamX lamM δ uHat t)
      {u : EuclideanSpace ℝ (Fin 3) | ‖u‖ = 1} (primerSteering B x lamX t) := by
  rw [isMinOn_iff]
  intro uHat huHat
  rw [fuelOptimalHamiltonian_eq, fuelOptimalHamiltonian_eq]
  let v := (Matrix.toEuclideanLin (B x t)).adjoint lamX
  have hprimer : inner ℝ v (primerSteering B x lamX t) = -‖v‖ := by
    change inner ℝ v ((-‖v‖⁻¹) • v) = -‖v‖
    rw [real_inner_smul_right, neg_mul, real_inner_self_eq_norm_sq]
    by_cases hv : v = 0
    · simp [hv]
    · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      rw [sq, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  have hcs : -‖v‖ ≤ inner ℝ v uHat := by
    have habs := abs_real_inner_le_norm v uHat
    rw [huHat, mul_one] at habs
    exact (abs_le.mp habs).1
  have hcoeff : 0 ≤ (T / m) * δ := mul_nonneg (div_nonneg hT hm.le) hδ
  have hmul : (T / m) * δ * inner ℝ v (primerSteering B x lamX t) ≤
      (T / m) * δ * inner ℝ v uHat := by
    rw [hprimer]
    exact mul_le_mul_of_nonneg_left hcs hcoeff
  change inner ℝ lamX (A x t) + (T / m) * δ * inner ℝ v (primerSteering B x lamX t) -
      lamM * (T / c) * δ ≤
    inner ℝ lamX (A x t) + (T / m) * δ * inner ℝ v uHat - lamM * (T / c) * δ
  linarith

/-- Value of the optimal control Hamiltonian evaluated at Lawden's primer steering vector. -/
theorem fuelOptimalHamiltonian_at_primerSteering
    (A : EuclideanSpace ℝ (Fin 6) → ℝ → EuclideanSpace ℝ (Fin 6))
    (B : EuclideanSpace ℝ (Fin 6) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    (T c : ℝ) (x : EuclideanSpace ℝ (Fin 6)) (m : ℝ)
    (lamX : EuclideanSpace ℝ (Fin 6)) (lamM δ t : ℝ) :
    fuelOptimalHamiltonian A B T c x m lamX lamM δ (primerSteering B x lamX t) t =
      inner ℝ lamX (A x t) -
        (T / m) * δ * ‖(Matrix.toEuclideanLin (B x t)).adjoint lamX‖ -
        lamM * (T / c) * δ := by
  rw [fuelOptimalHamiltonian_eq]
  let v := (Matrix.toEuclideanLin (B x t)).adjoint lamX
  have hprimer : inner ℝ v (primerSteering B x lamX t) = -‖v‖ := by
    change inner ℝ v ((-‖v‖⁻¹) • v) = -‖v‖
    rw [real_inner_smul_right, neg_mul, real_inner_self_eq_norm_sq]
    by_cases hv : v = 0
    · simp [hv]
    · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      rw [sq, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  change inner ℝ lamX (A x t) + (T / m) * δ * inner ℝ v (primerSteering B x lamX t) -
      lamM * (T / c) * δ =
    inner ℝ lamX (A x t) - (T / m) * δ * ‖v‖ - lamM * (T / c) * δ
  rw [hprimer]
  ring

/-- **Bang-off throttle optimality for general switching function `S`.** For `0 ≤ T` and `0 < c`,
`extremalThrottle (thrustSwitchingFun B c x m lamX lamM t)` minimizes the primer-steered
Hamiltonian over `δ ∈ [0, 1]`. -/
theorem isMinOn_fuelOptimalHamiltonian_throttle
    {A : EuclideanSpace ℝ (Fin 6) → ℝ → EuclideanSpace ℝ (Fin 6)}
    {B : EuclideanSpace ℝ (Fin 6) → ℝ → Matrix (Fin 6) (Fin 3) ℝ}
    {T c : ℝ} {x : EuclideanSpace ℝ (Fin 6)} {m : ℝ}
    {lamX : EuclideanSpace ℝ (Fin 6)} {lamM t : ℝ}
    (hT : 0 ≤ T) (hc : 0 < c) :
    IsMinOn
      (fun δ ↦ fuelOptimalHamiltonian A B T c x m lamX lamM δ (primerSteering B x lamX t) t)
      (Set.Icc (0 : ℝ) 1)
      (extremalThrottle (thrustSwitchingFun B c x m lamX lamM t)) := by
  rw [isMinOn_iff]
  intro δ hδ
  rw [fuelOptimalHamiltonian_at_primerSteering, fuelOptimalHamiltonian_at_primerSteering]
  let v := (Matrix.toEuclideanLin (B x t)).adjoint lamX
  let S := thrustSwitchingFun B c x m lamX lamM t
  have hrew : ∀ d : ℝ,
      -(T / m) * d * ‖v‖ - lamM * (T / c) * d = -(T / c) * (d * S) := fun d ↦ by
    have hmul : (T / c) * ((c * ‖v‖) / m) = (T / m) * ‖v‖ := by
      rw [div_mul_div_comm, mul_comm T (c * ‖v‖), mul_assoc,
        mul_div_mul_left _ _ hc.ne', div_mul_eq_mul_div, mul_comm ‖v‖ T]
    dsimp only [S]
    rw [thrustSwitchingFun_apply]
    calc -(T / m) * d * ‖v‖ - lamM * (T / c) * d
        = -d * ((T / m) * ‖v‖) - lamM * (T / c) * d := by ring
      _ = -d * ((T / c) * ((c * ‖v‖) / m)) - lamM * (T / c) * d := by rw [← hmul]
      _ = -(T / c) * (d * ((c * ‖v‖) / m + lamM)) := by ring
  have hS_le : δ * S ≤ extremalThrottle S * S := by
    rw [extremalThrottle_apply]
    split_ifs with hpos
    · rw [one_mul]
      exact mul_le_of_le_one_left hpos.le hδ.2
    · rw [zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos hδ.1 (not_lt.mp hpos)
  have hTc : 0 ≤ T / c := div_nonneg hT hc.le
  have hmul_le : -(T / c) * (extremalThrottle S * S) ≤ -(T / c) * (δ * S) := by
    nlinarith
  dsimp only [S, v] at hmul_le
  change inner ℝ lamX (A x t) - (T / m) * extremalThrottle S * ‖v‖ -
      lamM * (T / c) * extremalThrottle S ≤
    inner ℝ lamX (A x t) - (T / m) * δ * ‖v‖ - lamM * (T / c) * δ
  linarith [hrew (extremalThrottle S), hrew δ, hmul_le]

/-- **Full-throttle optimality (`δ* = 1`) when `S > 0`.** -/
theorem isMinOn_fuelOptimalHamiltonian_throttle_of_pos
    {A : EuclideanSpace ℝ (Fin 6) → ℝ → EuclideanSpace ℝ (Fin 6)}
    {B : EuclideanSpace ℝ (Fin 6) → ℝ → Matrix (Fin 6) (Fin 3) ℝ}
    {T c : ℝ} {x : EuclideanSpace ℝ (Fin 6)} {m : ℝ}
    {lamX : EuclideanSpace ℝ (Fin 6)} {lamM t : ℝ}
    (hT : 0 ≤ T) (hc : 0 < c)
    (hS : 0 < thrustSwitchingFun B c x m lamX lamM t) :
    IsMinOn
      (fun δ ↦ fuelOptimalHamiltonian A B T c x m lamX lamM δ (primerSteering B x lamX t) t)
      (Set.Icc (0 : ℝ) 1) 1 := by
  simpa only [extremalThrottle_eq_one_of_pos hS] using
    isMinOn_fuelOptimalHamiltonian_throttle (A := A) (B := B) (x := x) (m := m)
      (lamX := lamX) (lamM := lamM) (t := t) hT hc

/-- **Zero-throttle coasting optimality (`δ* = 0`) when `S < 0`.** -/
theorem isMinOn_fuelOptimalHamiltonian_throttle_of_neg
    {A : EuclideanSpace ℝ (Fin 6) → ℝ → EuclideanSpace ℝ (Fin 6)}
    {B : EuclideanSpace ℝ (Fin 6) → ℝ → Matrix (Fin 6) (Fin 3) ℝ}
    {T c : ℝ} {x : EuclideanSpace ℝ (Fin 6)} {m : ℝ}
    {lamX : EuclideanSpace ℝ (Fin 6)} {lamM t : ℝ}
    (hT : 0 ≤ T) (hc : 0 < c)
    (hS : thrustSwitchingFun B c x m lamX lamM t < 0) :
    IsMinOn
      (fun δ ↦ fuelOptimalHamiltonian A B T c x m lamX lamM δ (primerSteering B x lamX t) t)
      (Set.Icc (0 : ℝ) 1) 0 := by
  simpa only [extremalThrottle_eq_zero_of_neg hS] using
    isMinOn_fuelOptimalHamiltonian_throttle (A := A) (B := B) (x := x) (m := m)
      (lamX := lamX) (lamM := lamM) (t := t) hT hc

/-- **Joint Pontryagin minimization of the fuel-optimal Hamiltonian.** For `0 ≤ T`, `0 < c`, and
`0 < m`, `(extremalThrottle (thrustSwitchingFun B c x m lamX lamM t), primerSteering B x lamX t)`
jointly minimizes `(δ, \hat{u}) \mapsto H(x, m, \lambda_x, \lambda_m, \delta, \hat{u}, t)` over
`[0, 1] × \{\hat{u} \mid ‖\hat{u}‖ = 1\}`. -/
theorem isMinOn_fuelOptimalHamiltonian
    {A : EuclideanSpace ℝ (Fin 6) → ℝ → EuclideanSpace ℝ (Fin 6)}
    {B : EuclideanSpace ℝ (Fin 6) → ℝ → Matrix (Fin 6) (Fin 3) ℝ}
    {T c : ℝ} {x : EuclideanSpace ℝ (Fin 6)} {m : ℝ}
    {lamX : EuclideanSpace ℝ (Fin 6)} {lamM t : ℝ}
    (hT : 0 ≤ T) (hc : 0 < c) (hm : 0 < m) :
    IsMinOn
      (fun u : ℝ × EuclideanSpace ℝ (Fin 3) ↦
        fuelOptimalHamiltonian A B T c x m lamX lamM u.1 u.2 t)
      (Set.Icc (0 : ℝ) 1 ×ˢ {u : EuclideanSpace ℝ (Fin 3) | ‖u‖ = 1})
      (extremalThrottle (thrustSwitchingFun B c x m lamX lamM t), primerSteering B x lamX t) := by
  rintro ⟨δ, uHat⟩ ⟨hδ, huHat⟩
  have h1 := isMinOn_fuelOptimalHamiltonian_throttle (A := A) (B := B) (x := x) (m := m)
    (lamX := lamX) (lamM := lamM) (t := t) hT hc hδ
  have h2 := isMinOn_fuelOptimalHamiltonian_steering (A := A) (B := B) (c := c) (x := x)
    (lamX := lamX) (lamM := lamM) (t := t) hT hm hδ.1 huHat
  exact h1.trans h2

/-- Partial derivative of `fuelOptimalHamiltonian` with respect to spacecraft mass `m ≠ 0`,
matching `\dot{\lambda}_m = -\partial H / \partial m = (T / m^2)\,\delta\,\langle \mathbb{B}^\top
\lambda_x, \hat{u} \rangle`. -/
theorem hasDerivAt_fuelOptimalHamiltonian_mass
    (A : EuclideanSpace ℝ (Fin 6) → ℝ → EuclideanSpace ℝ (Fin 6))
    (B : EuclideanSpace ℝ (Fin 6) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    (T c : ℝ) (x : EuclideanSpace ℝ (Fin 6)) {m : ℝ} (hm : m ≠ 0)
    (lamX : EuclideanSpace ℝ (Fin 6)) (lamM δ : ℝ)
    (uHat : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasDerivAt
      (fun m' ↦ fuelOptimalHamiltonian A B T c x m' lamX lamM δ uHat t)
      (-(T / m ^ 2) * δ * inner ℝ ((Matrix.toEuclideanLin (B x t)).adjoint lamX) uHat) m := by
  simp_rw [fuelOptimalHamiltonian_eq]
  let α : ℝ := T * δ * inner ℝ ((Matrix.toEuclideanLin (B x t)).adjoint lamX) uHat
  have hinv : HasDerivAt (fun m' : ℝ ↦ α * m'⁻¹) (α * (-(m ^ 2)⁻¹)) m :=
    (hasDerivAt_inv hm).const_mul α
  have hfull := ((hasDerivAt_const m (inner ℝ lamX (A x t))).add hinv).sub
    (hasDerivAt_const m (lamM * (T / c) * δ))
  refine hfull.congr_of_eventuallyEq (Filter.Eventually.of_forall fun m' ↦ ?_) |>.congr_deriv ?_
  · dsimp only [α, Pi.add_apply, Pi.sub_apply, div_eq_mul_inv]
    ring
  · dsimp only [α, div_eq_mul_inv]
    ring

end HamiltonianAndControls

/-! ### 4. TPBVP boundary residual -/

section TPBVPResidual

/-- Two-point boundary-value problem (TPBVP) terminal shooting residual
`\Psi = [(x(t_f) - x_T)^\top, \lambda_m(t_f) + 1]^\top` `\eqref{eq:bcTPBVP}`. -/
def tpbvpResidual
    (xT : EuclideanSpace ℝ (Fin 6)) (x : ℝ → EuclideanSpace ℝ (Fin 6))
    (lamM : ℝ → ℝ) (tf : ℝ) : EuclideanSpace ℝ (Fin 6) × ℝ :=
  (x tf - xT, lamM tf + 1)

/-- Definitional unfolding of `tpbvpResidual`. -/
lemma tpbvpResidual_def
    (xT : EuclideanSpace ℝ (Fin 6)) (x : ℝ → EuclideanSpace ℝ (Fin 6))
    (lamM : ℝ → ℝ) (tf : ℝ) :
    tpbvpResidual xT x lamM tf = (x tf - xT, lamM tf + 1) := rfl

/-- Pointwise evaluation of `tpbvpResidual`. -/
@[simp, grind =]
lemma tpbvpResidual_apply
    (xT : EuclideanSpace ℝ (Fin 6)) (x : ℝ → EuclideanSpace ℝ (Fin 6))
    (lamM : ℝ → ℝ) (tf : ℝ) :
    tpbvpResidual xT x lamM tf = (x tf - xT, lamM tf + 1) := rfl

/-- Vanishing of the TPBVP shooting residual characterizes the fixed terminal state `x(t_f) = x_T`
together with the free-final-mass transversality condition `\lambda_m(t_f) = -1`. -/
theorem tpbvpResidual_eq_zero_iff
    (xT : EuclideanSpace ℝ (Fin 6)) (x : ℝ → EuclideanSpace ℝ (Fin 6))
    (lamM : ℝ → ℝ) (tf : ℝ) :
    tpbvpResidual xT x lamM tf = 0 ↔ x tf = xT ∧ lamM tf = -1 := by
  rw [tpbvpResidual_apply, Prod.mk_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

end TPBVPResidual

/-! ### 5. Mangasarian–Pontryagin global sufficiency bridge -/

section PontryaginSufficiency

private noncomputable def augProdInl :
    EuclideanSpace ℝ (Fin 6) →L[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 6) × ℝ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 6))
    ℝ).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 6)) ℝ)

private noncomputable def augProdInr :
    ℝ →L[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 6) × ℝ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 6))
    ℝ).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 6)) ℝ)

private lemma augProd_add (x : EuclideanSpace ℝ (Fin 6)) (m : ℝ) :
    augProdInl x + augProdInr m = WithLp.toLp 2 (x, m) := by
  rw [augProdInl, augProdInr]
  simp [← WithLp.toLp_add]

private lemma hasDerivAt_withLp_prodMk
    {f₁ : ℝ → EuclideanSpace ℝ (Fin 6)} {f₂ : ℝ → ℝ}
    {df₁ : EuclideanSpace ℝ (Fin 6)} {df₂ : ℝ} {t : ℝ}
    (hf₁ : HasDerivAt f₁ df₁ t) (hf₂ : HasDerivAt f₂ df₂ t) :
    HasDerivAt (fun s ↦ WithLp.toLp 2 (f₁ s, f₂ s)) (WithLp.toLp 2 (df₁, df₂)) t := by
  have h1 : HasDerivAt (fun s ↦ augProdInl (f₁ s)) (augProdInl df₁) t :=
    augProdInl.hasFDerivAt.comp_hasDerivAt t hf₁
  have h2 : HasDerivAt (fun s ↦ augProdInr (f₂ s)) (augProdInr df₂) t :=
    augProdInr.hasFDerivAt.comp_hasDerivAt t hf₂
  have hadd := h1.add h2
  rw [augProd_add] at hadd
  exact hadd.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ (augProd_add (f₁ s) (f₂ s)).symm)

private lemma isPiecewiseC1On_withLp_prodMk
    {f₁ : ℝ → EuclideanSpace ℝ (Fin 6)} {f₂ : ℝ → ℝ} {a b : ℝ}
    (hf₁ : TauCeti.IsPiecewiseC1On f₁ a b) (hf₂ : TauCeti.IsPiecewiseC1On f₂ a b) :
    TauCeti.IsPiecewiseC1On (fun s ↦ WithLp.toLp 2 (f₁ s, f₂ s)) a b := by
  have h1 : TauCeti.IsPiecewiseC1On (fun s ↦ augProdInl (f₁ s)) a b :=
    (augProdInl.contDiff (n := 1)).contDiffOn.comp_isPiecewiseC1On hf₁ (mapsTo_univ _ _)
  have h2 : TauCeti.IsPiecewiseC1On (fun s ↦ augProdInr (f₂ s)) a b :=
    (augProdInr.contDiff (n := 1)).contDiffOn.comp_isPiecewiseC1On hf₂ (mapsTo_univ _ _)
  simpa only [augProd_add] using h1.add h2

private lemma isPiecewiseAdmissibleProcess_of_isFuelOptimalTrajectory
    {A : EuclideanSpace ℝ (Fin 6) → ℝ → EuclideanSpace ℝ (Fin 6)}
    {B : EuclideanSpace ℝ (Fin 6) → ℝ → Matrix (Fin 6) (Fin 3) ℝ}
    {T c t₀ tf m₀ : ℝ} (ht : t₀ ≤ tf)
    {x₀ xT : EuclideanSpace ℝ (Fin 6)}
    {x : ℝ → EuclideanSpace ℝ (Fin 6)} {m δ : ℝ → ℝ}
    {uHat : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : IsFuelOptimalTrajectory A B T c t₀ tf x₀ xT x m δ uHat)
    (hm₀ : m t₀ = m₀) :
    Dynamics.IsPiecewiseAdmissibleProcess
      (fun t (z : WithLp 2 (EuclideanSpace ℝ (Fin 6) × ℝ)) (u : ℝ × EuclideanSpace ℝ (Fin 3)) ↦
        WithLp.toLp 2 (stateRhs A B T z.fst z.snd u.1 u.2 t, massRhs T c u.1))
      (fun (_ : ℝ) (_ : WithLp 2 (EuclideanSpace ℝ (Fin 6) × ℝ))
        (_ : ℝ × EuclideanSpace ℝ (Fin 3)) ↦ (0 : ℝ))
      (Set.Icc (0 : ℝ) 1 ×ˢ {u : EuclideanSpace ℝ (Fin 3) | ‖u‖ = 1})
      t₀ tf (WithLp.toLp 2 (x₀, m₀))
      (fun t ↦ WithLp.toLp 2 (x t, m t)) (fun t ↦ (δ t, uHat t)) := by
  obtain ⟨hx_pw, hm_pw, -, hδ_mem, hu_mem, ⟨F, hode⟩, hx₀, -⟩ :=
    isFuelOptimalTrajectory_iff.mp hx
  refine Dynamics.IsPiecewiseAdmissibleProcess.of_isPiecewiseC1On ht
    (by simp [hx₀, hm₀]) (isPiecewiseC1On_withLp_prodMk hx_pw hm_pw)
    (fun t ht_mem ↦ ⟨hδ_mem t ht_mem, hu_mem t ht_mem⟩)
    intervalIntegrable_const (F := F) fun t ht_mem ↦ ?_
  exact (hasDerivAt_withLp_prodMk (hode t ht_mem).1 (hode t ht_mem).2).deriv

/-- **Mangasarian–Pontryagin global sufficiency bridge.** On the `L²` Hilbert product
`WithLp 2 (EuclideanSpace ℝ (Fin 6) × ℝ)` with terminal cost `\Phi(x, m) = -m`, any admissible
rendezvous trajectory `(x^*, m^*, \delta^*, \hat{u}^*)` with `x^*(t_f) = x_T` and initial mass
`m^*(t_0) = m_0` that admits costate curves `(\lambda_x, \lambda_m)` minimizing the Hamiltonian
pointwise over `[0, 1] × \{\hat{u} \mid ‖\hat{u}‖ = 1\}`, satisfying the Mangasarian Hamiltonian
subgradient inequality in `(x, m)` and the free-final-mass transversality condition
`\lambda_m(t_f) = -1` `\eqref{eq:bcTPBVP}`, globally minimizes `fuelOptimalCost` among all
admissible rendezvous trajectories starting from `(x_0, m_0)` and reaching `x(t_f) = x_T`.

Bridges directly to `Dynamics.bolzaCost_le_of_pontryagin_conic_transversality` with the product
cone `⊥ × ⊤` (specializing `Dynamics.bolzaCost_le_of_pontryagin_fixed_endpoint` on the 6D state
factor while leaving terminal mass free). -/
theorem fuelOptimalCost_le_of_pontryagin_fixed_endpoint
    {A : EuclideanSpace ℝ (Fin 6) → ℝ → EuclideanSpace ℝ (Fin 6)}
    {B : EuclideanSpace ℝ (Fin 6) → ℝ → Matrix (Fin 6) (Fin 3) ℝ}
    {T c t₀ tf m₀ : ℝ} (ht : t₀ ≤ tf)
    {x₀ xT : EuclideanSpace ℝ (Fin 6)}
    {x_star : ℝ → EuclideanSpace ℝ (Fin 6)}
    {m_star δ_star : ℝ → ℝ}
    {uHat_star : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx_star : IsFuelOptimalTrajectory A B T c t₀ tf x₀ xT x_star m_star δ_star uHat_star)
    (hm_star_init : m_star t₀ = m₀)
    {lamX lamX' : ℝ → EuclideanSpace ℝ (Fin 6)}
    {lamM lamM' : ℝ → ℝ} {F_p : Finset ℝ}
    (hlamX_cont : ContinuousOn lamX (Set.Icc t₀ tf))
    (hlamM_cont : ContinuousOn lamM (Set.Icc t₀ tf))
    (hlamX'_int : IntervalIntegrable lamX' volume t₀ tf)
    (hlamM'_int : IntervalIntegrable lamM' volume t₀ tf)
    (hp_deriv : ∀ t ∈ Set.Ioo t₀ tf \ (F_p : Set ℝ),
      HasDerivAt lamX (lamX' t) t ∧ HasDerivAt lamM (lamM' t) t)
    (hmin : ∀ t ∈ Set.Ioo t₀ tf, ∀ δ ∈ Set.Icc (0 : ℝ) 1,
      ∀ uHat : EuclideanSpace ℝ (Fin 3), ‖uHat‖ = 1 →
      fuelOptimalHamiltonian A B T c (x_star t) (m_star t) (lamX t) (lamM t)
          (δ_star t) (uHat_star t) t ≤
        fuelOptimalHamiltonian A B T c (x_star t) (m_star t) (lamX t) (lamM t) δ uHat t)
    (hadj : ∀ t ∈ Set.Ioo t₀ tf, ∀ (y : EuclideanSpace ℝ (Fin 6)) (m' : ℝ),
      ∀ δ ∈ Set.Icc (0 : ℝ) 1, ∀ uHat : EuclideanSpace ℝ (Fin 3), ‖uHat‖ = 1 →
      -inner ℝ (lamX' t) (y - x_star t) - lamM' t * (m' - m_star t) ≤
        fuelOptimalHamiltonian A B T c y m' (lamX t) (lamM t) δ uHat t -
          fuelOptimalHamiltonian A B T c (x_star t) (m_star t) (lamX t) (lamM t) δ uHat t)
    (hlamM_term : lamM tf = -1)
    {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    {m δ : ℝ → ℝ}
    {uHat : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : IsFuelOptimalTrajectory A B T c t₀ tf x₀ xT x m δ uHat)
    (hm_init : m t₀ = m₀) :
    fuelOptimalCost m_star tf ≤ fuelOptimalCost m tf := by
  let H := WithLp 2 (EuclideanSpace ℝ (Fin 6) × ℝ)
  let U := ℝ × EuclideanSpace ℝ (Fin 3)
  let f : ℝ → H → U → H := fun t z u ↦
    WithLp.toLp 2 (stateRhs A B T z.fst z.snd u.1 u.2 t, massRhs T c u.1)
  let L : ℝ → H → U → ℝ := fun _ _ _ ↦ 0
  let Φ : H → ℝ := fun z ↦ -z.snd
  let Ω : Set U := Set.Icc (0 : ℝ) 1 ×ˢ {u : EuclideanSpace ℝ (Fin 3) | ‖u‖ = 1}
  let K : ProperCone ℝ H :=
    (⊥ : ProperCone ℝ (EuclideanSpace ℝ (Fin 6))).prodLp (⊤ : ProperCone ℝ ℝ)
  let x_ref : H := WithLp.toLp 2 (xT, (0 : ℝ))
  let ξ : H := WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 6)), (-1 : ℝ))
  let p : ℝ → H := fun t ↦ WithLp.toLp 2 (lamX t, lamM t)
  let p' : ℝ → H := fun t ↦ WithLp.toLp 2 (lamX' t, lamM' t)
  have hadm_star := isPiecewiseAdmissibleProcess_of_isFuelOptimalTrajectory ht hx_star hm_star_init
  have hadm := isPiecewiseAdmissibleProcess_of_isFuelOptimalTrajectory ht hx hm_init
  have hx_star_tf : x_star tf = xT := (isFuelOptimalTrajectory_iff.mp hx_star).2.2.2.2.2.2.2
  have hx_tf : x tf = xT := (isFuelOptimalTrajectory_iff.mp hx).2.2.2.2.2.2.2
  have hterm_star : WithLp.toLp 2 (x_star tf, m_star tf) - x_ref ∈ K := by
    rw [ProperCone.mem_prodLp_iff, ClosedSubmodule.mem_bot]
    refine ⟨?_, trivial⟩
    change (WithLp.toLp 2 (x_star tf, m_star tf) - x_ref).ofLp.1 = 0
    rw [WithLp.ofLp_sub]
    simp [x_ref, hx_star_tf]
  have hterm : WithLp.toLp 2 (x tf, m tf) - x_ref ∈ K := by
    rw [ProperCone.mem_prodLp_iff, ClosedSubmodule.mem_bot]
    refine ⟨?_, trivial⟩
    change (WithLp.toLp 2 (x tf, m tf) - x_ref).ofLp.1 = 0
    rw [WithLp.ofLp_sub]
    simp [x_ref, hx_tf]
  have hp_eq : p = fun t ↦ augProdInl (lamX t) + augProdInr (lamM t) :=
    funext fun t ↦ (augProd_add (lamX t) (lamM t)).symm
  have hp_cont : ContinuousOn p (Set.Icc t₀ tf) := by
    rw [hp_eq]
    exact (augProdInl.continuous.comp_continuousOn hlamX_cont).add
      (augProdInr.continuous.comp_continuousOn hlamM_cont)
  have hp'_eq : p' = fun t ↦ augProdInl (lamX' t) + augProdInr (lamM' t) :=
    funext fun t ↦ (augProd_add (lamX' t) (lamM' t)).symm
  have hp'_int : IntervalIntegrable p' volume t₀ tf := by
    rw [hp'_eq]
    exact IntervalIntegrable.add
      ⟨augProdInl.integrable_comp hlamX'_int.1, augProdInl.integrable_comp hlamX'_int.2⟩
      ⟨augProdInr.integrable_comp hlamM'_int.1, augProdInr.integrable_comp hlamM'_int.2⟩
  have hp_deriv : ∀ t ∈ Set.Ioo t₀ tf \ (F_p : Set ℝ), HasDerivAt p (p' t) t := fun t ht_mem ↦
    hasDerivAt_withLp_prodMk (hp_deriv t ht_mem).1 (hp_deriv t ht_mem).2
  have hH_eq : ∀ (t : ℝ) (z : H) (u : U),
      Dynamics.pontryaginHamiltonian f L t z (p t) u =
        fuelOptimalHamiltonian A B T c z.fst z.snd (lamX t) (lamM t) u.1 u.2 t := by
    intro t z u
    rw [Dynamics.pontryaginHamiltonian_apply, fuelOptimalHamiltonian_apply]
    dsimp only [f, L, p]
    rw [zero_add, WithLp.prod_inner_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
      RCLike.inner_apply, RCLike.conj_to_real]
    exact congrArg (inner ℝ (lamX t) _ + ·) (mul_comm _ _)
  have hmin_H : ∀ t ∈ Set.Ioo t₀ tf, ∀ u ∈ Ω,
      Dynamics.pontryaginHamiltonian f L t (WithLp.toLp 2 (x_star t, m_star t)) (p t)
          (δ_star t, uHat_star t) ≤
        Dynamics.pontryaginHamiltonian f L t (WithLp.toLp 2 (x_star t, m_star t)) (p t) u := by
    rintro t ht_mem ⟨δ', uHat'⟩ ⟨hδ', huHat'⟩
    rw [hH_eq, hH_eq]
    exact hmin t ht_mem δ' hδ' uHat' huHat'
  have hadj_H : ∀ t ∈ Set.Ioo t₀ tf, ∀ (y : H), ∀ u ∈ Ω,
      -inner ℝ (p' t) (y - WithLp.toLp 2 (x_star t, m_star t)) ≤
        Dynamics.pontryaginHamiltonian f L t y (p t) u -
          Dynamics.pontryaginHamiltonian f L t (WithLp.toLp 2 (x_star t, m_star t)) (p t) u := by
    rintro t ht_mem y ⟨δ', uHat'⟩ ⟨hδ', huHat'⟩
    rw [hH_eq, hH_eq]
    have hinner : -inner ℝ (p' t) (y - WithLp.toLp 2 (x_star t, m_star t)) =
        -inner ℝ (lamX' t) (y.fst - x_star t) - lamM' t * (y.snd - m_star t) := by
      dsimp only [p']
      rw [WithLp.prod_inner_apply, WithLp.ofLp_toLp, WithLp.ofLp_sub, WithLp.ofLp_toLp]
      simp only [Prod.fst_sub, Prod.snd_sub, RCLike.inner_apply, RCLike.conj_to_real]
      change -(inner ℝ (lamX' t) (y.ofLp.1 - x_star t) + (y.ofLp.2 - m_star t) * lamM' t) =
        -inner ℝ (lamX' t) (y.ofLp.1 - x_star t) - lamM' t * (y.ofLp.2 - m_star t)
      ring
    rw [hinner]
    exact hadj t ht_mem y.fst y.snd δ' hδ' uHat' huHat'
  have hΦ_sub : ∀ y : H, y - x_ref ∈ K →
      inner ℝ ξ (y - WithLp.toLp 2 (x_star tf, m_star tf)) ≤
        Φ y - Φ (WithLp.toLp 2 (x_star tf, m_star tf)) := by
    intro y _
    dsimp only [ξ, Φ]
    rw [WithLp.prod_inner_apply, WithLp.ofLp_toLp, WithLp.ofLp_sub, WithLp.ofLp_toLp]
    simp only [Prod.fst_sub, Prod.snd_sub, inner_zero_left, zero_add,
      RCLike.inner_apply, RCLike.conj_to_real, WithLp.toLp_snd]
    have hysnd : WithLp.snd y = y.ofLp.2 := rfl
    rw [hysnd]
    linarith
  have hpolar_aux : ∀ w : H, w ∈ K → inner ℝ (p tf - ξ) w = 0 := by
    intro w hw
    rw [ProperCone.mem_prodLp_iff] at hw
    have hwfst : w.ofLp.1 = 0 := ClosedSubmodule.mem_bot.mp hw.1
    dsimp only [p, ξ]
    rw [WithLp.prod_inner_apply, WithLp.ofLp_sub, WithLp.ofLp_toLp, WithLp.ofLp_toLp]
    simp only [Prod.fst_sub, Prod.snd_sub, hwfst, inner_zero_right, zero_add,
      RCLike.inner_apply, RCLike.conj_to_real, hlamM_term]
    ring
  have hpolar : p tf - ξ ∈ K.polar :=
    ProperCone.mem_polar_iff.mpr fun w hw ↦ by
      rw [real_inner_comm]
      exact (hpolar_aux w hw).le
  have hcomp : inner ℝ (p tf - ξ) (WithLp.toLp 2 (x_star tf, m_star tf) - x_ref) = 0 :=
    hpolar_aux _ hterm_star
  have hbolza := Dynamics.bolzaCost_le_of_pontryagin_conic_transversality ht
    hadm_star hterm_star hp_cont hp'_int hp_deriv hmin_H hadj_H hΦ_sub hpolar hcomp hadm hterm
  simpa only [Dynamics.bolzaCost_apply, L, Φ, intervalIntegral.integral_zero, zero_add,
    WithLp.toLp_snd, fuelOptimalCost_apply] using hbolza

end PontryaginSufficiency

/-! ### 6. Concrete non-degenerate intended-domain witnesses -/

section Witnesses

private noncomputable def witnessDrift (x : EuclideanSpace ℝ (Fin 6)) (_t : ℝ) :
    EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![x 3, x 4, x 5, 0, 0, 0]

private noncomputable def witnessControlMatrix (_x : EuclideanSpace ℝ (Fin 6)) (_t : ℝ) :
    Matrix (Fin 6) (Fin 3) ℝ :=
  Matrix.of ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

private noncomputable def witnessMass (t : ℝ) : ℝ :=
  if t ≤ 1 then 3 - t else 2

private noncomputable def witnessThrottle (t : ℝ) : ℝ :=
  if t ≤ 1 then 1 else 0

private noncomputable def witnessSteering (_t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1, 0, 0]

private noncomputable def witnessStateArc1 (t : ℝ) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2
    ![t * Real.log 3 + (3 - t) * Real.log (3 - t) - 3 * Real.log 3 + t,
      t, 2 - t, Real.log 3 - Real.log (3 - t), 1, -1]

private noncomputable def witnessStateArc2 (t : ℝ) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2
    ![(2 * Real.log 2 - 2 * Real.log 3 + 1) + (t - 1) * (Real.log 3 - Real.log 2),
      t, 2 - t, Real.log 3 - Real.log 2, 1, -1]

private noncomputable def witnessState (t : ℝ) : EuclideanSpace ℝ (Fin 6) :=
  if t ≤ 1 then witnessStateArc1 t else witnessStateArc2 t

private lemma witnessStateArc1_at_one : witnessStateArc1 1 = witnessStateArc2 1 := by
  ext i
  fin_cases i <;> simp [witnessStateArc1, witnessStateArc2] <;> norm_num
  ring

private lemma norm_witnessSteering (t : ℝ) : ‖witnessSteering t‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [witnessSteering, Fin.sum_univ_three]

private lemma hasDerivAt_toLp_fin6 {f : ℝ → Fin 6 → ℝ} (df : Fin 6 → ℝ) {t : ℝ}
    (hf : ∀ i : Fin 6, HasDerivAt (fun s ↦ f s i) (df i) t) :
    HasDerivAt (fun s ↦ WithLp.toLp 2 (f s)) (WithLp.toLp 2 df) t := by
  have hpi := hasFDerivAt_pi.mpr fun i ↦ (hf i).hasFDerivAt
  have hcomp :=
    ((EuclideanSpace.equiv (Fin 6) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp
      t hpi).hasDerivAt
  refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  ext i
  simp

private lemma contDiffOn_witnessStateArc1 :
    ContDiffOn ℝ 1 witnessStateArc1 (Set.uIcc 0 1) := by
  rw [uIcc_of_le zero_le_one]
  refine (WithLp.linearEquiv 2 ℝ
    (Fin 6 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun i ↦ ?_)
  fin_cases i
  · intro t ht
    have h3t : (3 : ℝ) - t ≠ 0 := by linarith [ht.2]
    refine (((contDiffAt_id.mul contDiffAt_const).add
      ((contDiffAt_const.sub contDiffAt_id).mul
        ((contDiffAt_const.sub contDiffAt_id).log h3t))).sub
      contDiffAt_const).add contDiffAt_id |>.contDiffWithinAt
  · exact contDiffOn_id
  · exact contDiffOn_const.sub contDiffOn_id
  · intro t ht
    have h3t : (3 : ℝ) - t ≠ 0 := by linarith [ht.2]
    exact (contDiffAt_const.sub
      ((contDiffAt_const.sub contDiffAt_id).log h3t)).contDiffWithinAt
  · exact contDiffOn_const
  · exact contDiffOn_const

private lemma contDiffOn_witnessStateArc2 :
    ContDiffOn ℝ 1 witnessStateArc2 (Set.uIcc 1 2) := by
  rw [uIcc_of_le (by norm_num)]
  refine (WithLp.linearEquiv 2 ℝ
    (Fin 6 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact (contDiffOn_const.add ((contDiffOn_id.sub contDiffOn_const).mul contDiffOn_const))
  · exact contDiffOn_id
  · exact contDiffOn_const.sub contDiffOn_id
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const

private lemma isPiecewiseC1On_witnessState :
    TauCeti.IsPiecewiseC1On witnessState 0 2 :=
  (TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_witnessStateArc1).if_le
    (TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_witnessStateArc2)
    zero_le_one (by norm_num) witnessStateArc1_at_one

private lemma isPiecewiseC1On_witnessMass :
    TauCeti.IsPiecewiseC1On witnessMass 0 2 := by
  have hm1 : TauCeti.IsPiecewiseC1On (fun t : ℝ ↦ 3 - t) 0 1 :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn (contDiffOn_const.sub contDiffOn_id)
  have hm2 : TauCeti.IsPiecewiseC1On (fun _ : ℝ ↦ (2 : ℝ)) 1 2 :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const
  exact hm1.if_le hm2 zero_le_one (by norm_num) (by norm_num)

private lemma hasDerivAt_witnessState_lt {t : ℝ} (ht : t < 1) :
    HasDerivAt witnessState
      (stateRhs witnessDrift witnessControlMatrix 1 (witnessState t)
        (witnessMass t) (witnessThrottle t) (witnessSteering t) t) t := by
  have h3t : 3 - t ≠ 0 := by linarith
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (3 - s)) (-(3 - t)⁻¹) t := by
    refine (((hasDerivAt_id t).const_sub 3).log h3t).congr_deriv ?_
    dsimp only [id_eq]
    ring
  have hmul : HasDerivAt (fun s : ℝ ↦ (3 - s) * Real.log (3 - s))
      ((-1) * Real.log (3 - t) + (3 - t) * (-(3 - t)⁻¹)) t :=
    ((hasDerivAt_id t).const_sub 3).mul hlog
  have hmul_val : (-1) * Real.log (3 - t) + (3 - t) * (-(3 - t)⁻¹) = -Real.log (3 - t) - 1 := by
    rw [mul_neg, mul_inv_cancel₀ h3t]
    ring
  have h0 : HasDerivAt
      (fun s : ℝ ↦ s * Real.log 3 + (3 - s) * Real.log (3 - s) - 3 * Real.log 3 + s)
      (Real.log 3 - Real.log (3 - t)) t := by
    have hd := ((((hasDerivAt_id t).mul_const (Real.log 3)).add hmul).sub_const
      (3 * Real.log 3)).add (hasDerivAt_id t)
    refine hd.congr_deriv ?_
    rw [hmul_val]
    ring
  have h3 : HasDerivAt (fun s : ℝ ↦ Real.log 3 - Real.log (3 - s)) ((3 - t)⁻¹) t := by
    have hd := (hasDerivAt_const t (Real.log 3)).sub hlog
    refine hd.congr_deriv ?_
    ring
  have harc1 : HasDerivAt witnessStateArc1
      (stateRhs witnessDrift witnessControlMatrix 1 (witnessState t)
        (witnessMass t) (witnessThrottle t) (witnessSteering t) t) t := by
    refine (hasDerivAt_toLp_fin6
      ![Real.log 3 - Real.log (3 - t), 1, -1, (3 - t)⁻¹, 0, 0] fun i ↦ ?_).congr_deriv ?_
    · fin_cases i
      · exact h0
      · exact hasDerivAt_id t
      · exact (hasDerivAt_id t).const_sub 2
      · exact h3
      · exact hasDerivAt_const t (1 : ℝ)
      · exact hasDerivAt_const t (-1 : ℝ)
    · ext i
      fin_cases i <;>
        simp [witnessState, ht.le, witnessStateArc1, witnessDrift, witnessControlMatrix,
          witnessMass, witnessThrottle, witnessSteering, Matrix.toLpLin_apply]
  refine harc1.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds ht] with s hs
  simp [witnessState, hs.le]

private lemma hasDerivAt_witnessState_gt {t : ℝ} (ht : 1 < t) :
    HasDerivAt witnessState
      (stateRhs witnessDrift witnessControlMatrix 1 (witnessState t)
        (witnessMass t) (witnessThrottle t) (witnessSteering t) t) t := by
  have hnot : ¬ t ≤ 1 := not_le.mpr ht
  have h0 : HasDerivAt
      (fun s : ℝ ↦ (2 * Real.log 2 - 2 * Real.log 3 + 1) + (s - 1) * (Real.log 3 - Real.log 2))
      (Real.log 3 - Real.log 2) t := by
    have hd := (hasDerivAt_const t (2 * Real.log 2 - 2 * Real.log 3 + 1)).add
      (((hasDerivAt_id t).sub_const 1).mul_const (Real.log 3 - Real.log 2))
    refine hd.congr_deriv ?_
    ring
  have harc2 : HasDerivAt witnessStateArc2
      (stateRhs witnessDrift witnessControlMatrix 1 (witnessState t)
        (witnessMass t) (witnessThrottle t) (witnessSteering t) t) t := by
    refine (hasDerivAt_toLp_fin6
      ![Real.log 3 - Real.log 2, 1, -1, 0, 0, 0] fun i ↦ ?_).congr_deriv ?_
    · fin_cases i
      · exact h0
      · exact hasDerivAt_id t
      · exact (hasDerivAt_id t).const_sub 2
      · exact hasDerivAt_const t (Real.log 3 - Real.log 2)
      · exact hasDerivAt_const t (1 : ℝ)
      · exact hasDerivAt_const t (-1 : ℝ)
    · ext i
      fin_cases i <;>
        simp [witnessState, hnot, witnessStateArc2, witnessDrift, witnessControlMatrix,
          witnessMass, witnessThrottle, witnessSteering]
  refine harc2.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  simp [witnessState, not_le.mpr hs]

/-- **Concrete active-thrust bang-off witness.** Inhabits `IsFuelOptimalTrajectory` on `[0, 2]`
with active thrust `T = 1 > 0`, exhaust velocity `c = 1 > 0`, strictly positive mass
`m(t) ≥ 2 > 0`, nontrivial 6D state evolution, and bang-off throttling (`δ = 1` on `[0, 1]`, `δ = 0`
on `(1, 2]`). -/
theorem fuelOptimalTrajectory_witness :
    let A : EuclideanSpace ℝ (Fin 6) → ℝ → EuclideanSpace ℝ (Fin 6) :=
      fun x _ ↦ WithLp.toLp 2 ![x 3, x 4, x 5, 0, 0, 0]
    let B : EuclideanSpace ℝ (Fin 6) → ℝ → Matrix (Fin 6) (Fin 3) ℝ :=
      fun _ _ ↦ Matrix.of
        ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
    let x : ℝ → EuclideanSpace ℝ (Fin 6) := fun t ↦
      if t ≤ 1 then
        WithLp.toLp 2
          ![t * Real.log 3 + (3 - t) * Real.log (3 - t) - 3 * Real.log 3 + t,
            t, 2 - t, Real.log 3 - Real.log (3 - t), 1, -1]
      else
        WithLp.toLp 2
          ![(2 * Real.log 2 - 2 * Real.log 3 + 1) + (t - 1) * (Real.log 3 - Real.log 2),
            t, 2 - t, Real.log 3 - Real.log 2, 1, -1]
    let m : ℝ → ℝ := fun t ↦ if t ≤ 1 then 3 - t else 2
    let δ : ℝ → ℝ := fun t ↦ if t ≤ 1 then 1 else 0
    let uHat : ℝ → EuclideanSpace ℝ (Fin 3) := fun _ ↦ WithLp.toLp 2 ![1, 0, 0]
    IsFuelOptimalTrajectory A B 1 1 0 2 (x 0) (x 2) x m δ uHat := by
  intro A B x m δ uHat
  change IsFuelOptimalTrajectory witnessDrift witnessControlMatrix 1 1 0 2
    (witnessState 0) (witnessState 2)
    witnessState witnessMass witnessThrottle witnessSteering
  refine isFuelOptimalTrajectory_iff.mpr
    ⟨isPiecewiseC1On_witnessState, isPiecewiseC1On_witnessMass, ?_, ?_,
      fun t _ ↦ norm_witnessSteering t, ⟨{1}, fun t ht ↦ ?_⟩, rfl, rfl⟩
  · intro t ht
    rw [witnessMass]
    split_ifs <;> linarith [ht.2]
  · intro t _
    rw [witnessThrottle]
    split_ifs <;> norm_num
  · have hne : t ≠ 1 := fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_singleton.mpr h))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨hasDerivAt_witnessState_lt hlt, ?_⟩
      have hm1 : HasDerivAt (fun s : ℝ ↦ 3 - s) (massRhs 1 1 (witnessThrottle t)) t := by
        simpa [massRhs, witnessThrottle, hlt.le] using (hasDerivAt_id t).const_sub 3
      refine hm1.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hlt] with s hs
      simp [witnessMass, hs.le]
    · refine ⟨hasDerivAt_witnessState_gt hgt, ?_⟩
      have hm2 : HasDerivAt (fun _ : ℝ ↦ (2 : ℝ)) (massRhs 1 1 (witnessThrottle t)) t := by
        simpa [massRhs, witnessThrottle, not_le.mpr hgt] using hasDerivAt_const t (2 : ℝ)
      refine hm2.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      simp [witnessMass, not_le.mpr hs]

/-- **Concrete TPBVP extremal witness.** On `fuelOptimalTrajectory_witness`, the adjoint curves
`\lambda_x(t) = (-1, 0, 0, t - 3, 0, 0)` and
`\lambda_m(t) = \mathbf{1}_{t \le 1}(-1 + \ln(3 - t) - \ln 2) + \mathbf{1}_{t > 1}(-1)` satisfy
the TPBVP boundary condition `\Psi = 0` `\eqref{eq:bcTPBVP}`, Lawden's primer steering
`\hat{u}^*`, bang-off switching `\delta^*(S)`, and the mass costate ODE `\dot{\lambda}_m`. -/
theorem fuelOptimalTPBVP_witness :
    let B : EuclideanSpace ℝ (Fin 6) → ℝ → Matrix (Fin 6) (Fin 3) ℝ :=
      fun _ _ ↦ Matrix.of
        ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
    let x : ℝ → EuclideanSpace ℝ (Fin 6) := fun t ↦
      if t ≤ 1 then
        WithLp.toLp 2
          ![t * Real.log 3 + (3 - t) * Real.log (3 - t) - 3 * Real.log 3 + t,
            t, 2 - t, Real.log 3 - Real.log (3 - t), 1, -1]
      else
        WithLp.toLp 2
          ![(2 * Real.log 2 - 2 * Real.log 3 + 1) + (t - 1) * (Real.log 3 - Real.log 2),
            t, 2 - t, Real.log 3 - Real.log 2, 1, -1]
    let m : ℝ → ℝ := fun t ↦ if t ≤ 1 then 3 - t else 2
    let δ : ℝ → ℝ := fun t ↦ if t ≤ 1 then 1 else 0
    let uHat : ℝ → EuclideanSpace ℝ (Fin 3) := fun _ ↦ WithLp.toLp 2 ![1, 0, 0]
    let lamX : ℝ → EuclideanSpace ℝ (Fin 6) := fun t ↦ WithLp.toLp 2 ![-1, 0, 0, t - 3, 0, 0]
    let lamM : ℝ → ℝ := fun t ↦ if t ≤ 1 then -1 + Real.log (3 - t) - Real.log 2 else -1
    tpbvpResidual (x 2) x lamM 2 = 0 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 2, primerSteering B (x t) (lamX t) t = uHat t) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 2 \ ({1} : Set ℝ),
        extremalThrottle (thrustSwitchingFun B 1 (x t) (m t) (lamX t) (lamM t) t) = δ t ∧
        HasDerivAt lamM
          (-(1 / m t ^ 2) * δ t *
            ‖(Matrix.toEuclideanLin (B (x t) t)).adjoint (lamX t)‖) t) := by
  intro B x m δ uHat lamX lamM
  change tpbvpResidual (witnessState 2) witnessState lamM 2 = 0 ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 2,
      primerSteering witnessControlMatrix (witnessState t) (lamX t) t = witnessSteering t) ∧
    (∀ t ∈ Set.Ioo (0 : ℝ) 2 \ ({1} : Set ℝ),
      extremalThrottle
        (thrustSwitchingFun witnessControlMatrix 1 (witnessState t) (witnessMass t)
          (lamX t) (lamM t) t) = witnessThrottle t ∧
      HasDerivAt lamM
        (-(1 / witnessMass t ^ 2) * witnessThrottle t *
          ‖(Matrix.toEuclideanLin (witnessControlMatrix (witnessState t) t)).adjoint (lamX t)‖)
        t)
  have hadj_eq : ∀ t : ℝ,
      (Matrix.toEuclideanLin (witnessControlMatrix (witnessState t) t)).adjoint (lamX t) =
        WithLp.toLp 2 ![t - 3, 0, 0] := by
    intro t
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    ext i
    fin_cases i <;>
      simp [witnessControlMatrix, lamX, Matrix.toLpLin_apply]
  have hadj_norm : ∀ t ∈ Set.Icc (0 : ℝ) 2,
      ‖(Matrix.toEuclideanLin (witnessControlMatrix (witnessState t) t)).adjoint (lamX t)‖ =
        3 - t := by
    intro t ht
    rw [hadj_eq t, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
    rw [Real.sqrt_sq_eq_abs, abs_of_nonpos (by linarith [ht.2])]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [tpbvpResidual_eq_zero_iff]
    exact ⟨rfl, by simp [lamM]⟩
  · intro t ht
    rw [primerSteering_apply, hadj_norm t ht, hadj_eq t]
    have hpos : 0 < 3 - t := by linarith [ht.2]
    ext i
    fin_cases i
    · simp only [witnessSteering, PiLp.smul_apply, smul_eq_mul]
      change -(3 - t)⁻¹ * (t - 3) = 1
      field_simp [hpos.ne']
      ring
    · simp [witnessSteering]
    · simp [witnessSteering]
  · intro t ht
    have hne : t ≠ 1 := ht.2
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) 2 := Ioo_subset_Icc_self ht.1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hS_eq : thrustSwitchingFun witnessControlMatrix 1 (witnessState t) (witnessMass t)
          (lamX t) (lamM t) t = Real.log ((3 - t) / 2) := by
        rw [thrustSwitchingFun_apply, hadj_norm t ht_Icc]
        simp only [witnessMass, hlt.le, ↓reduceIte, lamM, one_mul]
        have h3t : 3 - t ≠ 0 := by linarith
        have h3t_pos : 0 < 3 - t := by linarith
        rw [div_self h3t, Real.log_div h3t_pos.ne' (by norm_num)]
        ring
      have hS_pos : 0 < thrustSwitchingFun witnessControlMatrix 1 (witnessState t) (witnessMass t)
          (lamX t) (lamM t) t := by
        rw [hS_eq]
        exact Real.log_pos (by linarith)
      refine ⟨extremalThrottle_eq_one_of_pos hS_pos |>.trans
        (by simp [witnessThrottle, hlt.le]), ?_⟩
      have h3t : 3 - t ≠ 0 := by linarith
      have hd : HasDerivAt (fun s : ℝ ↦ -1 + Real.log (3 - s) - Real.log 2) (-(3 - t)⁻¹) t := by
        refine ((((hasDerivAt_id t).const_sub 3).log h3t).const_add (-1) |>.sub_const
          (Real.log 2)).congr_deriv ?_
        dsimp only [id_eq]
        ring
      refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [Iio_mem_nhds hlt] with s hs
        simp [lamM, hs.le]
      · rw [hadj_norm t ht_Icc]
        simp only [witnessMass, witnessThrottle, hlt.le, ↓reduceIte]
        field_simp [h3t]
    · have hnot : ¬ t ≤ 1 := not_le.mpr hgt
      have hS_eq : thrustSwitchingFun witnessControlMatrix 1 (witnessState t) (witnessMass t)
          (lamX t) (lamM t) t = (1 - t) / 2 := by
        rw [thrustSwitchingFun_apply, hadj_norm t ht_Icc]
        simp only [witnessMass, hnot, ↓reduceIte, lamM, one_mul]
        ring
      have hS_neg : thrustSwitchingFun witnessControlMatrix 1 (witnessState t) (witnessMass t)
          (lamX t) (lamM t) t < 0 := by
        rw [hS_eq]
        linarith
      refine ⟨extremalThrottle_eq_zero_of_neg hS_neg |>.trans
        (by simp [witnessThrottle, hnot]), ?_⟩
      have hd := hasDerivAt_const t (-1 : ℝ)
      refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [Ioi_mem_nhds hgt] with s hs
        simp [lamM, not_le.mpr hs]
      · simp [witnessThrottle, hnot]

/-- **Concrete Mangasarian–Pontryagin sufficiency witness.** Instantiates
`fuelOptimalCost_le_of_pontryagin_fixed_endpoint` on a coasting extremal with active propulsion
parameters `T = 1 > 0`, `c = 1 > 0`, initial mass `m₀ = 3 > 0`, nontrivial 6D state evolution, and
transversality `\lambda_m(2) = -1`, proving global optimality over all competing rendezvous
trajectories. -/
theorem fuelOptimalSufficiency_witness :
    let A : EuclideanSpace ℝ (Fin 6) → ℝ → EuclideanSpace ℝ (Fin 6) :=
      fun x _ ↦ WithLp.toLp 2 ![x 3, x 4, x 5, 0, 0, 0]
    let B : EuclideanSpace ℝ (Fin 6) → ℝ → Matrix (Fin 6) (Fin 3) ℝ :=
      fun _ _ ↦ Matrix.of
        ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
    let x₀ : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 ![0, 0, 2, 0, 1, -1]
    let xT : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 ![0, 2, 0, 0, 1, -1]
    let x_star : ℝ → EuclideanSpace ℝ (Fin 6) := fun t ↦ WithLp.toLp 2 ![0, t, 2 - t, 0, 1, -1]
    let m_star : ℝ → ℝ := fun _ ↦ 3
    let δ_star : ℝ → ℝ := fun _ ↦ 0
    let uHat_star : ℝ → EuclideanSpace ℝ (Fin 3) := fun _ ↦ WithLp.toLp 2 ![1, 0, 0]
    IsFuelOptimalTrajectory A B 1 1 0 2 x₀ xT x_star m_star δ_star uHat_star ∧
      ∀ (x : ℝ → EuclideanSpace ℝ (Fin 6)) (m δ : ℝ → ℝ) (uHat : ℝ → EuclideanSpace ℝ (Fin 3)),
        IsFuelOptimalTrajectory A B 1 1 0 2 x₀ xT x m δ uHat →
        m 0 = 3 →
        fuelOptimalCost m_star 2 ≤ fuelOptimalCost m 2 := by
  intro A B x₀ xT x_star m_star δ_star uHat_star
  change IsFuelOptimalTrajectory witnessDrift witnessControlMatrix 1 1 0 2
      x₀ xT x_star m_star δ_star witnessSteering ∧
    ∀ (x : ℝ → EuclideanSpace ℝ (Fin 6)) (m δ : ℝ → ℝ) (uHat : ℝ → EuclideanSpace ℝ (Fin 3)),
      IsFuelOptimalTrajectory witnessDrift witnessControlMatrix 1 1 0 2 x₀ xT x m δ uHat →
      m 0 = 3 →
      fuelOptimalCost m_star 2 ≤ fuelOptimalCost m 2
  have hx_star_pw : TauCeti.IsPiecewiseC1On x_star 0 2 := by
    refine TauCeti.IsPiecewiseC1On.of_contDiffOn
      ((WithLp.linearEquiv 2 ℝ
        (Fin 6 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
        (contDiffOn_pi.mpr fun i ↦ ?_))
    fin_cases i
    · exact contDiffOn_const
    · exact contDiffOn_id
    · exact contDiffOn_const.sub contDiffOn_id
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
  have hx_star_deriv : ∀ t : ℝ,
      HasDerivAt x_star
        (stateRhs witnessDrift witnessControlMatrix 1 (x_star t)
          (m_star t) (δ_star t) (witnessSteering t) t) t := by
    intro t
    refine (hasDerivAt_toLp_fin6 ![0, 1, -1, 0, 0, 0] fun i ↦ ?_).congr_deriv ?_
    · fin_cases i
      · exact hasDerivAt_const t (0 : ℝ)
      · exact hasDerivAt_id t
      · exact (hasDerivAt_id t).const_sub 2
      · exact hasDerivAt_const t (0 : ℝ)
      · exact hasDerivAt_const t (1 : ℝ)
      · exact hasDerivAt_const t (-1 : ℝ)
    · ext i
      fin_cases i <;> simp [x_star, witnessDrift, witnessControlMatrix, δ_star]
  have hx_star : IsFuelOptimalTrajectory witnessDrift witnessControlMatrix 1 1 0 2
      x₀ xT x_star m_star δ_star witnessSteering := by
    refine isFuelOptimalTrajectory_iff.mpr
      ⟨hx_star_pw, TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const,
        fun _ _ ↦ by norm_num, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩,
        fun t _ ↦ norm_witnessSteering t, ⟨∅, fun t _ ↦ ⟨hx_star_deriv t, ?_⟩⟩, ?_, ?_⟩
    · simpa [massRhs, m_star, δ_star] using hasDerivAt_const t (3 : ℝ)
    · ext i; fin_cases i <;> simp [x_star, x₀]
    · ext i; fin_cases i <;> simp [x_star, xT]
  refine ⟨hx_star, fun x m δ uHat hx hm₀ ↦ ?_⟩
  refine fuelOptimalCost_le_of_pontryagin_fixed_endpoint (by norm_num) hx_star rfl
    (lamX := fun _ ↦ 0) (lamX' := fun _ ↦ 0) (lamM := fun _ ↦ -1) (lamM' := fun _ ↦ 0)
    (F_p := ∅)
    continuousOn_const continuousOn_const intervalIntegrable_const intervalIntegrable_const
    (fun t _ ↦ ⟨hasDerivAt_const t 0, hasDerivAt_const t (-1 : ℝ)⟩)
    (fun t _ δ' hδ' uHat' _ ↦ ?_) (fun t _ y m' δ' _ uHat' _ ↦ ?_) rfl hx hm₀
  · simp [fuelOptimalHamiltonian_apply, massRhs_apply, δ_star, hδ'.1]
  · simp [fuelOptimalHamiltonian_apply]

end Witnesses

end Papers.arxiv_2409_03884
