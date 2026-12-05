module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Garbaczewski, M. Zaba, "Killing versus
   branching: Unexplored facets of diffusive relaxation", arXiv:2403.07164 (v1),
   https://arxiv.org/abs/2403.07164v1, DOI: https://doi.org/10.1103/PhysRevE.110.014127. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Distribution.DerivNotation
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fokker-Planck Generator, Ground-State Similarity, and Euclidean Action

This module formalizes Section I (Eqs. 2–18) of P. Garbaczewski and M. Żaba,
*Killing versus branching: Unexplored facets of diffusive relaxation* (`arXiv:2403.07164v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Fokker-Planck forward generator (`Eq. 2`)**: the one-dimensional forward operator
   `fokkerPlanckOp1D` with diffusion coefficient $\nu = 1/2$ and its $d$-dimensional counterpart
   `fokkerPlanckOp` on `EuclideanSpace ℝ (Fin d)`.
2. **Hydrodynamic velocities & continuity equation (`Section I.A`)**: osmotic velocity
   `osmoticVelocity1D`, current velocity `currentVelocity1D`, probability current
   `probabilityCurrent1D`, the continuity identity $L^* \rho = -\partial_x j$, and vanishing
   current for the stationary Gibbs-Boltzmann density $\rho_*(x) = Z^{-1} \exp(-2\phi(x))$.
3. **Ground-state similarity transformation (`Eqs. 3–6, 14`)**: the induced Feynman-Kac
   potential $\mathcal{V}(x) = \frac{1}{2}((\phi'(x))^2 - \phi''(x))$, the Schrödinger-type
   Hamiltonian $H = -\frac{1}{2}\partial_x^2 + \mathcal{V}$, the ground-state identity
   $H(\rho_*^{1/2}) = 0$, the Doob similarity relation
   $L^*(\Psi \rho_*^{1/2}) = -\rho_*^{1/2} H\Psi$, the shifted-derivative factorization
   $L^* = \frac{1}{2}(\partial_x - b)^2 - \mathcal{V}$, the exponential conjugation
   $e^{\phi} L^* (e^{-\phi} f) = -H f$, and a counterexample
   `eq14_literal_positive_sign_false` to the sign typo in Eq. (14) of the source text.
4. **Euclidean Lagrangian action decomposition (`Eqs. 9–13`)**: algebraic expansion of
   $\mathcal{L}(x, v) = \frac{1}{2}(v - b(x))^2 + \frac{1}{2} b'(x)$ and the boundary-term
   decomposition $\int_0^t \mathcal{L}(x(\tau), \dot{x}(\tau))\,d\tau =
   \phi(x(t)) - \phi(x(0)) + \int_0^t \mathcal{L}_{\mathrm{st}}(x(\tau), \dot{x}(\tau))\,d\tau$.
5. **Exemplary potentials (`Eqs. 17–18`)**: normalized ground states, zero ground-state energy,
   and negativity intervals for the downward-shifted harmonic oscillator and infinite well.
-/

public section

namespace Papers.arxiv_2403_07164

private theorem contDiffAt_two_differentiableAt_deriv {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (deriv f) x := by
  have hf' : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (m := 1) le_rfl
  have h1 : ContDiffAt ℝ 1 (deriv f) x :=
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff (n := 1)).comp_contDiffAt x hf'
  exact h1.differentiableAt one_ne_zero

private theorem contDiff_two_contDiff_one_deriv {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (deriv f) := by
  have hf' : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) le_rfl
  exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff (n := 1)).comp hf'

/-! ### 1. Fokker-Planck Forward Generator (Eq. 2) -/

/-- One-dimensional Fokker-Planck forward generator `L* ρ(x) = (1/2) ρ''(x) - (b ρ)'(x)`
with rescaled diffusion constant `ν = 1/2` (Eq. 2). -/
@[expose] noncomputable def fokkerPlanckOp1D (b ρ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * deriv (deriv ρ) x - deriv (fun y ↦ b y * ρ y) x

theorem fokkerPlanckOp1D_def (b ρ : ℝ → ℝ) :
    fokkerPlanckOp1D b ρ = fun x ↦
      (1 / 2 : ℝ) * deriv (deriv ρ) x - deriv (fun y ↦ b y * ρ y) x :=
  rfl

@[simp]
theorem fokkerPlanckOp1D_apply (b ρ : ℝ → ℝ) (x : ℝ) :
    fokkerPlanckOp1D b ρ x =
      (1 / 2 : ℝ) * deriv (deriv ρ) x - deriv (fun y ↦ b y * ρ y) x :=
  rfl

/-- `d`-dimensional Fokker-Planck forward generator on `EuclideanSpace ℝ (Fin d)` with `ν = 1/2`:
`L* ρ(x) = (1/2) Δρ(x) - ∑ i, ∂ᵢ(bᵢ ρ)(x)` (Eq. 2). -/
@[expose] noncomputable def fokkerPlanckOp {d : ℕ}
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * Laplacian.laplacian ρ x -
    ∑ i : Fin d,
      fderiv ℝ (fun y ↦ b y i * ρ y) x (EuclideanSpace.basisFun (Fin d) ℝ i)

theorem fokkerPlanckOp_def {d : ℕ}
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) :
    fokkerPlanckOp b ρ = fun x ↦
      (1 / 2 : ℝ) * Laplacian.laplacian ρ x -
        ∑ i : Fin d,
          fderiv ℝ (fun y ↦ b y i * ρ y) x (EuclideanSpace.basisFun (Fin d) ℝ i) :=
  rfl

@[simp]
theorem fokkerPlanckOp_apply {d : ℕ}
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fokkerPlanckOp b ρ x =
      (1 / 2 : ℝ) * Laplacian.laplacian ρ x -
        ∑ i : Fin d,
          fderiv ℝ (fun y ↦ b y i * ρ y) x (EuclideanSpace.basisFun (Fin d) ℝ i) :=
  rfl

/-- Additivity of the `d`-dimensional Fokker-Planck forward generator on `C²` densities. -/
theorem fokkerPlanckOp_add {d : ℕ}
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {ρ₁ ρ₂ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hb : DifferentiableAt ℝ b x)
    (hρ₁ : ContDiffAt ℝ 2 ρ₁ x) (hρ₂ : ContDiffAt ℝ 2 ρ₂ x) :
    fokkerPlanckOp b (ρ₁ + ρ₂) x = fokkerPlanckOp b ρ₁ x + fokkerPlanckOp b ρ₂ x := by
  have h₁ : DifferentiableAt ℝ ρ₁ x := hρ₁.differentiableAt (by decide)
  have h₂ : DifferentiableAt ℝ ρ₂ x := hρ₂.differentiableAt (by decide)
  simp only [fokkerPlanckOp_apply, Pi.add_apply, hρ₁.laplacian_add hρ₂]
  have hsum :
      (∑ i : Fin d, fderiv ℝ (fun y ↦ b y i * (ρ₁ y + ρ₂ y)) x
        (EuclideanSpace.basisFun (Fin d) ℝ i)) =
      (∑ i : Fin d, fderiv ℝ (fun y ↦ b y i * ρ₁ y) x
        (EuclideanSpace.basisFun (Fin d) ℝ i)) +
      (∑ i : Fin d, fderiv ℝ (fun y ↦ b y i * ρ₂ y) x
        (EuclideanSpace.basisFun (Fin d) ℝ i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
    have hbi : DifferentiableAt ℝ (fun y ↦ b y i) x :=
      (p.hasFDerivAt.comp x hb.hasFDerivAt).differentiableAt
    have hadd : fderiv ℝ (fun y ↦ b y i * (ρ₁ y + ρ₂ y)) x =
        fderiv ℝ (fun y ↦ b y i * ρ₁ y) x + fderiv ℝ (fun y ↦ b y i * ρ₂ y) x := by
      have heq : (fun y ↦ b y i * (ρ₁ y + ρ₂ y)) =
          fun y ↦ b y i * ρ₁ y + b y i * ρ₂ y := by
        ext y; ring
      rw [heq]
      exact ((hbi.mul h₁).hasFDerivAt.add (hbi.mul h₂).hasFDerivAt).fderiv
    rw [hadd, add_apply]
  rw [hsum]
  ring

/-! ### 2. Hydrodynamic Velocities, Continuity Equation, and Gibbs-Boltzmann Equilibrium -/

/-- Osmotic velocity `u(x) = ∂ₓ ln(ρ(x)^{1/2})` (Section I.A). -/
@[expose] noncomputable def osmoticVelocity1D (ρ : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (fun y ↦ Real.log (Real.sqrt (ρ y))) x

theorem osmoticVelocity1D_def (ρ : ℝ → ℝ) :
    osmoticVelocity1D ρ = fun x ↦ deriv (fun y ↦ Real.log (Real.sqrt (ρ y))) x :=
  rfl

@[simp]
theorem osmoticVelocity1D_apply (ρ : ℝ → ℝ) (x : ℝ) :
    osmoticVelocity1D ρ x = deriv (fun y ↦ Real.log (Real.sqrt (ρ y))) x :=
  rfl

/-- Current velocity `v(x) = b(x) - u(x)` (Section I.A). -/
@[expose] noncomputable def currentVelocity1D (b ρ : ℝ → ℝ) (x : ℝ) : ℝ :=
  b x - osmoticVelocity1D ρ x

theorem currentVelocity1D_def (b ρ : ℝ → ℝ) :
    currentVelocity1D b ρ = fun x ↦ b x - osmoticVelocity1D ρ x :=
  rfl

@[simp]
theorem currentVelocity1D_apply (b ρ : ℝ → ℝ) (x : ℝ) :
    currentVelocity1D b ρ x = b x - osmoticVelocity1D ρ x :=
  rfl

/-- Probability current `j(x) = v(x) ρ(x)` (Section I.A). -/
@[expose] noncomputable def probabilityCurrent1D (b ρ : ℝ → ℝ) (x : ℝ) : ℝ :=
  currentVelocity1D b ρ x * ρ x

theorem probabilityCurrent1D_def (b ρ : ℝ → ℝ) :
    probabilityCurrent1D b ρ = fun x ↦ currentVelocity1D b ρ x * ρ x :=
  rfl

@[simp]
theorem probabilityCurrent1D_apply (b ρ : ℝ → ℝ) (x : ℝ) :
    probabilityCurrent1D b ρ x = currentVelocity1D b ρ x * ρ x :=
  rfl

/-- For a differentiable positive density `ρ`, the osmotic velocity satisfies
`u(x) = (1/2) ρ'(x) / ρ(x)`. -/
theorem osmoticVelocity1D_eq_half_deriv_div {ρ : ℝ → ℝ} {x : ℝ}
    (hρ : DifferentiableAt ℝ ρ x) (hpos : 0 < ρ x) :
    osmoticVelocity1D ρ x = (1 / 2 : ℝ) * deriv ρ x / ρ x := by
  have hsqrt : HasDerivAt (fun y ↦ Real.sqrt (ρ y))
      ((1 / (2 * Real.sqrt (ρ x))) * deriv ρ x) x :=
    (Real.hasDerivAt_sqrt hpos.ne').comp x hρ.hasDerivAt
  have hlog : HasDerivAt (fun y ↦ Real.log (Real.sqrt (ρ y)))
      (((1 / (2 * Real.sqrt (ρ x))) * deriv ρ x) / Real.sqrt (ρ x)) x :=
    hsqrt.log (Real.sqrt_pos.mpr hpos).ne'
  rw [osmoticVelocity1D_apply, hlog.deriv]
  have hsq : Real.sqrt (ρ x) * Real.sqrt (ρ x) = ρ x := Real.mul_self_sqrt hpos.le
  field_simp [hpos.ne', (Real.sqrt_pos.mpr hpos).ne']
  rw [sq, hsq, mul_comm]

/-- Explicit formula `j(x) = b(x) ρ(x) - (1/2) ρ'(x)` for a differentiable positive density. -/
theorem probabilityCurrent1D_eq {b ρ : ℝ → ℝ} {x : ℝ}
    (hρ : DifferentiableAt ℝ ρ x) (hpos : 0 < ρ x) :
    probabilityCurrent1D b ρ x = b x * ρ x - (1 / 2 : ℝ) * deriv ρ x := by
  rw [probabilityCurrent1D_apply, currentVelocity1D_apply,
    osmoticVelocity1D_eq_half_deriv_div hρ hpos]
  field_simp [hpos.ne']

/-- Continuity equation `L* ρ(x) = -∂ₓ j(x)` for a `C²` positive density `ρ` and `C¹` drift `b`
(Section I.A). -/
theorem fokkerPlanckOp1D_eq_neg_deriv_probabilityCurrent {b ρ : ℝ → ℝ} {x : ℝ}
    (hb : DifferentiableAt ℝ b x) (hρ : ContDiffAt ℝ 2 ρ x) (hpos : 0 < ρ x) :
    fokkerPlanckOp1D b ρ x = -deriv (probabilityCurrent1D b ρ) x := by
  have hρ₁ : DifferentiableAt ℝ ρ x := hρ.differentiableAt (by decide)
  have hdρ : DifferentiableAt ℝ (deriv ρ) x := contDiffAt_two_differentiableAt_deriv hρ
  have hev_diff : ∀ᶠ y in nhds x, DifferentiableAt ℝ ρ y :=
    (hρ.eventually (by decide)).mono fun y hy ↦ hy.differentiableAt (by decide)
  have hev_pos : ∀ᶠ y in nhds x, 0 < ρ y :=
    hρ₁.continuousAt.eventually (Ioi_mem_nhds hpos)
  have hev_j : probabilityCurrent1D b ρ =ᶠ[nhds x]
      fun y ↦ b y * ρ y - (1 / 2 : ℝ) * deriv ρ y := by
    filter_upwards [hev_diff, hev_pos] with y hy_diff hy_pos
    exact probabilityCurrent1D_eq hy_diff hy_pos
  have hj_deriv : deriv (probabilityCurrent1D b ρ) x =
      deriv (fun y ↦ b y * ρ y) x - (1 / 2 : ℝ) * deriv (deriv ρ) x := by
    rw [hev_j.deriv_eq]
    have hmul : HasDerivAt (fun y ↦ b y * ρ y) (deriv (fun y ↦ b y * ρ y) x) x :=
      (hb.mul hρ₁).hasDerivAt
    have hhalf : HasDerivAt (fun y ↦ (1 / 2 : ℝ) * deriv ρ y)
        ((1 / 2 : ℝ) * deriv (deriv ρ) x) x :=
      hdρ.hasDerivAt.const_mul (1 / 2 : ℝ)
    exact (hmul.sub hhalf).deriv
  rw [fokkerPlanckOp1D_apply, hj_deriv]
  ring

/-- Stationary Gibbs-Boltzmann density `ρ_*(x) = Z⁻¹ exp(-2 φ(x))` with `U(x) = 2 φ(x)`
(Section I.A). -/
@[expose] noncomputable def gibbsBoltzmannDensity1D (φ : ℝ → ℝ) (Z x : ℝ) : ℝ :=
  Z⁻¹ * Real.exp (-2 * φ x)

theorem gibbsBoltzmannDensity1D_def (φ : ℝ → ℝ) (Z : ℝ) :
    gibbsBoltzmannDensity1D φ Z = fun x ↦ Z⁻¹ * Real.exp (-2 * φ x) :=
  rfl

@[simp]
theorem gibbsBoltzmannDensity1D_apply (φ : ℝ → ℝ) (Z x : ℝ) :
    gibbsBoltzmannDensity1D φ Z x = Z⁻¹ * Real.exp (-2 * φ x) :=
  rfl

/-- Positivity of `gibbsBoltzmannDensity1D` when `Z > 0`. -/
theorem gibbsBoltzmannDensity1D_pos (φ : ℝ → ℝ) {Z : ℝ} (hZ : 0 < Z) (x : ℝ) :
    0 < gibbsBoltzmannDensity1D φ Z x :=
  mul_pos (inv_pos.mpr hZ) (Real.exp_pos _)

/-- Square root of the stationary Gibbs-Boltzmann density for `Z ≥ 0`:
`ρ_*(x)^{1/2} = Z^{-1/2} exp(-φ(x))`. -/
theorem sqrt_gibbsBoltzmannDensity1D (φ : ℝ → ℝ) {Z : ℝ} (hZ : 0 ≤ Z) (x : ℝ) :
    Real.sqrt (gibbsBoltzmannDensity1D φ Z x) = Real.sqrt Z⁻¹ * Real.exp (-φ x) := by
  rw [gibbsBoltzmannDensity1D_apply, Real.sqrt_mul (inv_nonneg.mpr hZ)]
  have hexp : Real.exp (-2 * φ x) = (Real.exp (-φ x)) ^ 2 := by
    rw [sq, ← Real.exp_add]
    ring_nf
  rw [hexp, Real.sqrt_sq (Real.exp_nonneg _)]

/-- Osmotic velocity of the Gibbs-Boltzmann density equals `-φ'(x)` for `Z > 0`. -/
theorem osmoticVelocity1D_gibbsBoltzmann {φ : ℝ → ℝ} {Z x : ℝ}
    (hφ : DifferentiableAt ℝ φ x) (hZ : 0 < Z) :
    osmoticVelocity1D (gibbsBoltzmannDensity1D φ Z) x = -deriv φ x := by
  have hfun : (fun y ↦ Real.log (Real.sqrt (gibbsBoltzmannDensity1D φ Z y))) =
      fun y ↦ Real.log (Real.sqrt Z⁻¹) - φ y := by
    ext y
    rw [sqrt_gibbsBoltzmannDensity1D φ hZ.le y,
      Real.log_mul (Real.sqrt_pos.mpr (inv_pos.mpr hZ)).ne' (Real.exp_ne_zero _),
      Real.log_exp]
    ring
  rw [osmoticVelocity1D_apply, hfun]
  have hd : HasDerivAt (fun y ↦ Real.log (Real.sqrt Z⁻¹) - φ y) (0 - deriv φ x) x :=
    (hasDerivAt_const x (Real.log (Real.sqrt Z⁻¹))).sub hφ.hasDerivAt
  rw [hd.deriv, zero_sub]

/-- Stationary equilibrium under conservative drift `b = -φ'`: `u_* = b`, `v_* = 0`, `j_* = 0`,
and `L* ρ_* = 0` (Section I.A). -/
theorem stationary_gibbsBoltzmann1D_current_zero {φ : ℝ → ℝ} {Z x : ℝ}
    (hφ : ContDiffAt ℝ 2 φ x) (hZ : 0 < Z) :
    osmoticVelocity1D (gibbsBoltzmannDensity1D φ Z) x = -deriv φ x ∧
      currentVelocity1D (fun y ↦ -deriv φ y) (gibbsBoltzmannDensity1D φ Z) x = 0 ∧
      probabilityCurrent1D (fun y ↦ -deriv φ y) (gibbsBoltzmannDensity1D φ Z) x = 0 ∧
      fokkerPlanckOp1D (fun y ↦ -deriv φ y) (gibbsBoltzmannDensity1D φ Z) x = 0 := by
  have hφ₁ : DifferentiableAt ℝ φ x := hφ.differentiableAt (by decide)
  have hu : osmoticVelocity1D (gibbsBoltzmannDensity1D φ Z) x = -deriv φ x :=
    osmoticVelocity1D_gibbsBoltzmann hφ₁ hZ
  have hv : currentVelocity1D (fun y ↦ -deriv φ y) (gibbsBoltzmannDensity1D φ Z) x = 0 := by
    rw [currentVelocity1D_apply, hu, sub_self]
  have hj : probabilityCurrent1D (fun y ↦ -deriv φ y) (gibbsBoltzmannDensity1D φ Z) x = 0 := by
    rw [probabilityCurrent1D_apply, hv, zero_mul]
  refine ⟨hu, hv, hj, ?_⟩
  have hb : DifferentiableAt ℝ (fun y ↦ -deriv φ y) x :=
    (contDiffAt_two_differentiableAt_deriv hφ).neg
  have hρ_cd : ContDiffAt ℝ 2 (gibbsBoltzmannDensity1D φ Z) x := by
    have hlin : ContDiffAt ℝ 2 (fun y ↦ -2 * φ y) x := hφ.const_smul (-2 : ℝ)
    have hexp : ContDiffAt ℝ 2 (fun y ↦ Real.exp (-2 * φ y)) x :=
      Real.contDiff_exp.contDiffAt.comp x hlin
    exact hexp.const_smul Z⁻¹
  rw [fokkerPlanckOp1D_eq_neg_deriv_probabilityCurrent hb hρ_cd
    (gibbsBoltzmannDensity1D_pos φ hZ x)]
  have hev_φ : ∀ᶠ y in nhds x, DifferentiableAt ℝ φ y :=
    (hφ.eventually (by decide)).mono fun y hy ↦ hy.differentiableAt (by decide)
  have hev_j : probabilityCurrent1D (fun y ↦ -deriv φ y) (gibbsBoltzmannDensity1D φ Z) =ᶠ[nhds x]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [hev_φ] with y hy
    rw [probabilityCurrent1D_apply, currentVelocity1D_apply,
      osmoticVelocity1D_gibbsBoltzmann hy hZ, sub_self, zero_mul]
  rw [hev_j.deriv_eq, deriv_const, neg_zero]

/-! ### 3. Induced Feynman-Kac Potential, Hamiltonian, and Ground-State Similarity (Eqs. 3–6, 14) -/

/-- Induced Feynman-Kac potential `𝒱(x) = (1/2)((φ'(x))^2 - φ''(x))` (Eq. 5). -/
@[expose] noncomputable def inducedFeynmanKacPotential1D (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((deriv φ x) ^ 2 - deriv (deriv φ) x)

theorem inducedFeynmanKacPotential1D_def (φ : ℝ → ℝ) :
    inducedFeynmanKacPotential1D φ = fun x ↦
      (1 / 2 : ℝ) * ((deriv φ x) ^ 2 - deriv (deriv φ) x) :=
  rfl

@[simp]
theorem inducedFeynmanKacPotential1D_apply (φ : ℝ → ℝ) (x : ℝ) :
    inducedFeynmanKacPotential1D φ x =
      (1 / 2 : ℝ) * ((deriv φ x) ^ 2 - deriv (deriv φ) x) :=
  rfl

/-- Induced Feynman-Kac potential expressed via the drift `b`:
`𝒱(x) = (1/2)(b(x)^2 + b'(x))` (Eq. 5). -/
@[expose] noncomputable def inducedFeynmanKacPotentialOfDrift1D (b : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((b x) ^ 2 + deriv b x)

theorem inducedFeynmanKacPotentialOfDrift1D_def (b : ℝ → ℝ) :
    inducedFeynmanKacPotentialOfDrift1D b = fun x ↦
      (1 / 2 : ℝ) * ((b x) ^ 2 + deriv b x) :=
  rfl

@[simp]
theorem inducedFeynmanKacPotentialOfDrift1D_apply (b : ℝ → ℝ) (x : ℝ) :
    inducedFeynmanKacPotentialOfDrift1D b x =
      (1 / 2 : ℝ) * ((b x) ^ 2 + deriv b x) :=
  rfl

/-- Equivalence of the two expressions in Eq. (5) when `b = -φ'`. -/
theorem inducedFeynmanKacPotentialOfDrift1D_neg_deriv (φ : ℝ → ℝ) (x : ℝ) :
    inducedFeynmanKacPotentialOfDrift1D (fun y ↦ -deriv φ y) x =
      inducedFeynmanKacPotential1D φ x := by
  have hd : deriv (fun y ↦ -deriv φ y) x = -deriv (deriv φ) x := deriv.neg
  rw [inducedFeynmanKacPotentialOfDrift1D_apply, inducedFeynmanKacPotential1D_apply, hd]
  ring

/-- Generalized Schrödinger Hamiltonian `H Ψ(x) = -(1/2) Ψ''(x) + V(x) Ψ(x)` (Eqs. 4, 14). -/
@[expose] noncomputable def schrodingerHamiltonian1D (V Ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * deriv (deriv Ψ) x + V x * Ψ x

theorem schrodingerHamiltonian1D_def (V Ψ : ℝ → ℝ) :
    schrodingerHamiltonian1D V Ψ = fun x ↦
      -(1 / 2 : ℝ) * deriv (deriv Ψ) x + V x * Ψ x :=
  rfl

@[simp]
theorem schrodingerHamiltonian1D_apply (V Ψ : ℝ → ℝ) (x : ℝ) :
    schrodingerHamiltonian1D V Ψ x =
      -(1 / 2 : ℝ) * deriv (deriv Ψ) x + V x * Ψ x :=
  rfl

/-- First derivative of `ρ_*(x)^{1/2}`: `(ρ_*^{1/2})'(x) = -φ'(x) ρ_*(x)^{1/2}`. -/
theorem deriv_sqrt_gibbsBoltzmann1D {φ : ℝ → ℝ} {Z x : ℝ}
    (hφ : DifferentiableAt ℝ φ x) (hZ : 0 < Z) :
    deriv (fun y ↦ Real.sqrt (gibbsBoltzmannDensity1D φ Z y)) x =
      -deriv φ x * Real.sqrt (gibbsBoltzmannDensity1D φ Z x) := by
  have hfun : (fun y ↦ Real.sqrt (gibbsBoltzmannDensity1D φ Z y)) =
      fun y ↦ Real.sqrt Z⁻¹ * Real.exp (-φ y) := by
    ext y; exact sqrt_gibbsBoltzmannDensity1D φ hZ.le y
  rw [hfun]
  have hd : HasDerivAt (fun y ↦ Real.sqrt Z⁻¹ * Real.exp (-φ y))
      (Real.sqrt Z⁻¹ * (Real.exp (-φ x) * -deriv φ x)) x :=
    (hφ.hasDerivAt.neg.exp).const_mul (Real.sqrt Z⁻¹)
  rw [hd.deriv, sqrt_gibbsBoltzmannDensity1D φ hZ.le x]
  ring

/-- Second derivative of `ρ_*(x)^{1/2}`:
`(ρ_*^{1/2})''(x) = ((φ'(x))^2 - φ''(x)) ρ_*(x)^{1/2}`. -/
theorem deriv_deriv_sqrt_gibbsBoltzmann1D {φ : ℝ → ℝ} {Z x : ℝ}
    (hφ : ContDiffAt ℝ 2 φ x) (hZ : 0 < Z) :
    deriv (deriv (fun y ↦ Real.sqrt (gibbsBoltzmannDensity1D φ Z y))) x =
      ((deriv φ x) ^ 2 - deriv (deriv φ) x) *
        Real.sqrt (gibbsBoltzmannDensity1D φ Z x) := by
  have hφ₁ : DifferentiableAt ℝ φ x := hφ.differentiableAt (by decide)
  have hdφ : DifferentiableAt ℝ (deriv φ) x := contDiffAt_two_differentiableAt_deriv hφ
  have hev_φ : ∀ᶠ y in nhds x, DifferentiableAt ℝ φ y :=
    (hφ.eventually (by decide)).mono fun y hy ↦ hy.differentiableAt (by decide)
  have hev_d : deriv (fun y ↦ Real.sqrt (gibbsBoltzmannDensity1D φ Z y)) =ᶠ[nhds x]
      fun y ↦ -deriv φ y * Real.sqrt (gibbsBoltzmannDensity1D φ Z y) := by
    filter_upwards [hev_φ] with y hy
    exact deriv_sqrt_gibbsBoltzmann1D hy hZ
  have hsqrt_d : HasDerivAt (fun y ↦ Real.sqrt (gibbsBoltzmannDensity1D φ Z y))
      (-deriv φ x * Real.sqrt (gibbsBoltzmannDensity1D φ Z x)) x := by
    rw [← deriv_sqrt_gibbsBoltzmann1D hφ₁ hZ]
    have hcd_s : ContDiffAt ℝ 2 (fun y ↦ Real.sqrt (gibbsBoltzmannDensity1D φ Z y)) x := by
      have hfun : (fun y ↦ Real.sqrt (gibbsBoltzmannDensity1D φ Z y)) =
          fun y ↦ Real.sqrt Z⁻¹ * Real.exp (-φ y) := by
        ext y; exact sqrt_gibbsBoltzmannDensity1D φ hZ.le y
      rw [hfun]
      exact (Real.contDiff_exp.contDiffAt.comp x hφ.neg).const_smul (Real.sqrt Z⁻¹)
    exact (hcd_s.differentiableAt (by decide)).hasDerivAt
  rw [hev_d.deriv_eq]
  have hprod : HasDerivAt (fun y ↦ -deriv φ y * Real.sqrt (gibbsBoltzmannDensity1D φ Z y))
      (-deriv (deriv φ) x * Real.sqrt (gibbsBoltzmannDensity1D φ Z x) +
        -deriv φ x * (-deriv φ x * Real.sqrt (gibbsBoltzmannDensity1D φ Z x))) x :=
    hdφ.hasDerivAt.neg.mul hsqrt_d
  rw [hprod.deriv]
  ring

/-- Ground-state potential formula `(1/2) (ρ_*^{1/2})'' / ρ_*^{1/2} = 𝒱(x)` (Eq. 5). -/
theorem half_deriv_deriv_sqrt_gibbsBoltzmann_div {φ : ℝ → ℝ} {Z x : ℝ}
    (hφ : ContDiffAt ℝ 2 φ x) (hZ : 0 < Z) :
    (1 / 2 : ℝ) * deriv (deriv (fun y ↦ Real.sqrt (gibbsBoltzmannDensity1D φ Z y))) x /
        Real.sqrt (gibbsBoltzmannDensity1D φ Z x) =
      inducedFeynmanKacPotential1D φ x := by
  have hpos : 0 < Real.sqrt (gibbsBoltzmannDensity1D φ Z x) :=
    Real.sqrt_pos.mpr (gibbsBoltzmannDensity1D_pos φ hZ x)
  rw [deriv_deriv_sqrt_gibbsBoltzmann1D hφ hZ, inducedFeynmanKacPotential1D_apply]
  field_simp [hpos.ne']

/-- Zero bottom eigenvalue `H(ρ_*^{1/2}) = 0` for the induced Feynman-Kac potential (Eq. 5). -/
theorem schrodingerHamiltonian1D_sqrt_gibbsBoltzmann_eq_zero {φ : ℝ → ℝ} {Z x : ℝ}
    (hφ : ContDiffAt ℝ 2 φ x) (hZ : 0 < Z) :
    schrodingerHamiltonian1D (inducedFeynmanKacPotential1D φ)
      (fun y ↦ Real.sqrt (gibbsBoltzmannDensity1D φ Z y)) x = 0 := by
  rw [schrodingerHamiltonian1D_apply, deriv_deriv_sqrt_gibbsBoltzmann1D hφ hZ,
    inducedFeynmanKacPotential1D_apply]
  ring

/-- Doob ground-state similarity identity `L*(Ψ ρ_*^{1/2})(x) = -ρ_*^{1/2}(x) (H Ψ)(x)`
under conservative drift `b = -φ'` (Eqs. 3–4). -/
theorem fokkerPlanckOp1D_mul_sqrt_gibbsBoltzmann {φ Ψ : ℝ → ℝ} {Z x : ℝ}
    (hφ : ContDiffAt ℝ 2 φ x) (hΨ : ContDiffAt ℝ 2 Ψ x) (hZ : 0 < Z) :
    fokkerPlanckOp1D (fun y ↦ -deriv φ y)
        (fun y ↦ Ψ y * Real.sqrt (gibbsBoltzmannDensity1D φ Z y)) x =
      -Real.sqrt (gibbsBoltzmannDensity1D φ Z x) *
        schrodingerHamiltonian1D (inducedFeynmanKacPotential1D φ) Ψ x := by
  have hφ₁ : DifferentiableAt ℝ φ x := hφ.differentiableAt (by decide)
  have hdφ : DifferentiableAt ℝ (deriv φ) x := contDiffAt_two_differentiableAt_deriv hφ
  have hΨ₁ : DifferentiableAt ℝ Ψ x := hΨ.differentiableAt (by decide)
  have hdΨ : DifferentiableAt ℝ (deriv Ψ) x := contDiffAt_two_differentiableAt_deriv hΨ
  set s : ℝ → ℝ := fun y ↦ Real.sqrt (gibbsBoltzmannDensity1D φ Z y)
  have hs_cd : ContDiffAt ℝ 2 s x := by
    have hfun : s = fun y ↦ Real.sqrt Z⁻¹ * Real.exp (-φ y) := by
      ext y; exact sqrt_gibbsBoltzmannDensity1D φ hZ.le y
    rw [hfun]
    exact (Real.contDiff_exp.contDiffAt.comp x hφ.neg).const_smul (Real.sqrt Z⁻¹)
  have hs₁ : DifferentiableAt ℝ s x := hs_cd.differentiableAt (by decide)
  have hds₁ : deriv s x = -deriv φ x * s x := deriv_sqrt_gibbsBoltzmann1D hφ₁ hZ
  have hds₂ : deriv (deriv s) x = ((deriv φ x) ^ 2 - deriv (deriv φ) x) * s x :=
    deriv_deriv_sqrt_gibbsBoltzmann1D hφ hZ
  have hev_Ψ : ∀ᶠ y in nhds x, DifferentiableAt ℝ Ψ y :=
    (hΨ.eventually (by decide)).mono fun y hy ↦ hy.differentiableAt (by decide)
  have hev_s : ∀ᶠ y in nhds x, DifferentiableAt ℝ s y :=
    (hs_cd.eventually (by decide)).mono fun y hy ↦ hy.differentiableAt (by decide)
  have hev_d1 : deriv (fun y ↦ Ψ y * s y) =ᶠ[nhds x]
      fun y ↦ deriv Ψ y * s y + Ψ y * deriv s y := by
    filter_upwards [hev_Ψ, hev_s] with y hyΨ hys
    exact deriv_mul hyΨ hys
  have hd2_prod : deriv (deriv (fun y ↦ Ψ y * s y)) x =
      deriv (deriv Ψ) x * s x + 2 * deriv Ψ x * deriv s x + Ψ x * deriv (deriv s) x := by
    rw [hev_d1.deriv_eq]
    have hds_diff : DifferentiableAt ℝ (deriv s) x :=
      contDiffAt_two_differentiableAt_deriv hs_cd
    have hterm1 : HasDerivAt (fun y ↦ deriv Ψ y * s y)
        (deriv (deriv Ψ) x * s x + deriv Ψ x * deriv s x) x :=
      hdΨ.hasDerivAt.mul hs₁.hasDerivAt
    have hterm2 : HasDerivAt (fun y ↦ Ψ y * deriv s y)
        (deriv Ψ x * deriv s x + Ψ x * deriv (deriv s) x) x :=
      hΨ₁.hasDerivAt.mul hds_diff.hasDerivAt
    have hsum_d : HasDerivAt (fun y ↦ deriv Ψ y * s y + Ψ y * deriv s y)
        ((deriv (deriv Ψ) x * s x + deriv Ψ x * deriv s x) +
          (deriv Ψ x * deriv s x + Ψ x * deriv (deriv s) x)) x :=
      hterm1.add hterm2
    rw [hsum_d.deriv]
    ring
  have hd_drift : deriv (fun y ↦ -deriv φ y * (Ψ y * s y)) x =
      -deriv (deriv φ) x * (Ψ x * s x) +
        -deriv φ x * (deriv Ψ x * s x + Ψ x * deriv s x) := by
    have h1 : HasDerivAt (fun y ↦ -deriv φ y) (-deriv (deriv φ) x) x := hdφ.hasDerivAt.neg
    have h2 : HasDerivAt (fun y ↦ Ψ y * s y) (deriv Ψ x * s x + Ψ x * deriv s x) x :=
      hΨ₁.hasDerivAt.mul hs₁.hasDerivAt
    have hprod_d : HasDerivAt (fun y ↦ -deriv φ y * (Ψ y * s y))
        (-deriv (deriv φ) x * (Ψ x * s x) +
          -deriv φ x * (deriv Ψ x * s x + Ψ x * deriv s x)) x :=
      h1.mul h2
    rw [hprod_d.deriv]
  rw [fokkerPlanckOp1D_apply, hd2_prod, hd_drift, hds₁, hds₂,
    schrodingerHamiltonian1D_apply, inducedFeynmanKacPotential1D_apply]
  ring

/-- Equivalence of the Fokker-Planck evolution `∂_t ρ = L* ρ` (Eq. 2) and the generalized
Schrödinger evolution `∂_t Ψ = -H Ψ` (Eq. 4) under the factorization `ρ = Ψ ρ_*^{1/2}` (Eq. 3). -/
theorem fokkerPlanck_eq_iff_schrodinger_eq {φ : ℝ → ℝ} {Ψ ρ : ℝ → ℝ → ℝ} {Z x t : ℝ}
    (hφ : ContDiffAt ℝ 2 φ x) (hΨx : ContDiffAt ℝ 2 (fun y ↦ Ψ y t) x)
    (hΨt : DifferentiableAt ℝ (Ψ x) t) (hZ : 0 < Z)
    (hfac : ∀ y s, ρ y s = Ψ y s * Real.sqrt (gibbsBoltzmannDensity1D φ Z y)) :
    deriv (ρ x) t = fokkerPlanckOp1D (fun y ↦ -deriv φ y) (fun y ↦ ρ y t) x ↔
      deriv (Ψ x) t =
        -schrodingerHamiltonian1D (inducedFeynmanKacPotential1D φ) (fun y ↦ Ψ y t) x := by
  set c : ℝ := Real.sqrt (gibbsBoltzmannDensity1D φ Z x)
  have hc : 0 < c := Real.sqrt_pos.mpr (gibbsBoltzmannDensity1D_pos φ hZ x)
  have hρt : deriv (ρ x) t = deriv (Ψ x) t * c := by
    have hfun : ρ x = fun s ↦ Ψ x s * c := by ext s; exact hfac x s
    rw [hfun]
    exact (hΨt.hasDerivAt.mul_const c).deriv
  have hfp : fokkerPlanckOp1D (fun y ↦ -deriv φ y) (fun y ↦ ρ y t) x =
      -schrodingerHamiltonian1D (inducedFeynmanKacPotential1D φ) (fun y ↦ Ψ y t) x * c := by
    have hfun : (fun y ↦ ρ y t) = fun y ↦ Ψ y t * Real.sqrt (gibbsBoltzmannDensity1D φ Z y) := by
      ext y; exact hfac y t
    rw [hfun, fokkerPlanckOp1D_mul_sqrt_gibbsBoltzmann hφ hΨx hZ]
    ring
  rw [hρt, hfp]
  exact mul_left_inj' hc.ne'

/-- Shifted first-order differential operator `(∂ₓ - b) f(x) = f'(x) - b(x) f(x)` (Eq. 6). -/
@[expose] noncomputable def shiftedDeriv1D (b f : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv f x - b x * f x

/-- Iterated shifted operator `(∂ₓ - b)² f(x) = (∂ₓ - b)((∂ₓ - b) f)(x)` (Eq. 6). -/
@[expose] noncomputable def shiftedDerivSq1D (b f : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (shiftedDeriv1D b f) x - b x * shiftedDeriv1D b f x

/-- Operator factorization `L* f(x) = (1/2) (∂ₓ - b)² f(x) - 𝒱(x) f(x)` (Eq. 6). -/
theorem fokkerPlanckOp1D_eq_shifted_square_sub_potential {b f : ℝ → ℝ} {x : ℝ}
    (hb : DifferentiableAt ℝ b x) (hf : ContDiffAt ℝ 2 f x) :
    fokkerPlanckOp1D b f x =
      (1 / 2 : ℝ) * shiftedDerivSq1D b f x -
        inducedFeynmanKacPotentialOfDrift1D b x * f x := by
  have hf₁ : DifferentiableAt ℝ f x := hf.differentiableAt (by decide)
  have hdf : DifferentiableAt ℝ (deriv f) x := contDiffAt_two_differentiableAt_deriv hf
  have hsh : deriv (shiftedDeriv1D b f) x =
      deriv (deriv f) x - (deriv b x * f x + b x * deriv f x) := by
    have hmul : HasDerivAt (fun y ↦ b y * f y) (deriv b x * f x + b x * deriv f x) x :=
      hb.hasDerivAt.mul hf₁.hasDerivAt
    exact (hdf.hasDerivAt.sub hmul).deriv
  have hmul : deriv (fun y ↦ b y * f y) x = deriv b x * f x + b x * deriv f x :=
    deriv_mul hb hf₁
  rw [fokkerPlanckOp1D_apply, shiftedDerivSq1D, hsh, shiftedDeriv1D, hmul,
    inducedFeynmanKacPotentialOfDrift1D_apply]
  ring

/-- Exponential conjugation of the derivative `e^{φ(x)} ∂ₓ(e^{-φ} f)(x) = f'(x) - φ'(x) f(x)`
(Section I.B, line 137). -/
theorem exp_mul_deriv_exp_neg_mul {φ f : ℝ → ℝ} {x : ℝ}
    (hφ : DifferentiableAt ℝ φ x) (hf : DifferentiableAt ℝ f x) :
    Real.exp (φ x) * deriv (fun y ↦ Real.exp (-φ y) * f y) x =
      deriv f x - deriv φ x * f x := by
  have hd : HasDerivAt (fun y ↦ Real.exp (-φ y) * f y)
      ((Real.exp (-φ x) * -deriv φ x) * f x + Real.exp (-φ x) * deriv f x) x :=
    (hφ.hasDerivAt.neg.exp).mul hf.hasDerivAt
  rw [hd.deriv]
  have h1 : Real.exp (φ x) * Real.exp (-φ x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    Real.exp (φ x) * ((Real.exp (-φ x) * -deriv φ x) * f x + Real.exp (-φ x) * deriv f x)
      = (Real.exp (φ x) * Real.exp (-φ x)) * (deriv f x - deriv φ x * f x) := by ring
    _ = deriv f x - deriv φ x * f x := by rw [h1, one_mul]

/-- Exponential similarity identity `e^{φ(x)} L*(e^{-φ} f)(x) = -H f(x)` under conservative
drift `b = -φ'` (Eq. 14, correcting the overall sign). -/
theorem exp_mul_fokkerPlanckOp1D_exp_neg_mul {φ f : ℝ → ℝ} {x : ℝ}
    (hφ : ContDiffAt ℝ 2 φ x) (hf : ContDiffAt ℝ 2 f x) :
    Real.exp (φ x) *
        fokkerPlanckOp1D (fun y ↦ -deriv φ y) (fun y ↦ Real.exp (-φ y) * f y) x =
      -schrodingerHamiltonian1D (inducedFeynmanKacPotential1D φ) f x := by
  have hsqrt : ∀ y, Real.sqrt (gibbsBoltzmannDensity1D φ 1 y) = Real.exp (-φ y) := by
    intro y
    rw [sqrt_gibbsBoltzmannDensity1D φ zero_le_one y, inv_one, Real.sqrt_one, one_mul]
  have hdoob := fokkerPlanckOp1D_mul_sqrt_gibbsBoltzmann (Ψ := f) hφ hf zero_lt_one
  simp only [hsqrt] at hdoob
  have hcomm : (fun y ↦ Real.exp (-φ y) * f y) = fun y ↦ f y * Real.exp (-φ y) := by
    ext y; ring
  rw [hcomm, hdoob]
  have h1 : Real.exp (φ x) * Real.exp (-φ x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    Real.exp (φ x) * (-Real.exp (-φ x) *
        schrodingerHamiltonian1D (inducedFeynmanKacPotential1D φ) f x)
      = -(Real.exp (φ x) * Real.exp (-φ x)) *
          schrodingerHamiltonian1D (inducedFeynmanKacPotential1D φ) f x := by ring
    _ = -schrodingerHamiltonian1D (inducedFeynmanKacPotential1D φ) f x := by rw [h1, neg_one_mul]

/-- Counterexample showing that Eq. (14) written literally with `+H` (`e^{φ} L* e^{-φ} = H`)
in `killingbranching.tex` is false: for `φ = 0` and `f(x) = x²` at `x = 0`, `LHS = 1 ≠ -1 = RHS`. -/
theorem eq14_literal_positive_sign_false :
    ¬ (∀ (φ f : ℝ → ℝ), ContDiff ℝ 2 φ → ContDiff ℝ 2 f → ∀ x : ℝ,
      Real.exp (φ x) *
          fokkerPlanckOp1D (fun y ↦ -deriv φ y) (fun y ↦ Real.exp (-φ y) * f y) x =
        schrodingerHamiltonian1D (inducedFeynmanKacPotential1D φ) f x) := by
  intro h
  have h0 := h (fun _ ↦ (0 : ℝ)) (fun x ↦ x ^ 2) contDiff_const (contDiff_id.pow 2) 0
  have hd0 : deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ (0 : ℝ) := by
    ext y; exact deriv_const y (0 : ℝ)
  have hdx2 : deriv (fun y : ℝ ↦ y ^ 2) = fun y ↦ 2 * y := by
    ext y
    simp
  have hd2x2 : deriv (fun y : ℝ ↦ 2 * y) 0 = 2 := by
    simp
  simp only [fokkerPlanckOp1D_apply, schrodingerHamiltonian1D_apply,
    inducedFeynmanKacPotential1D_apply, hd0, hdx2, hd2x2, Real.exp_zero, neg_zero, zero_mul,
    one_mul, sub_zero] at h0
  norm_num at h0

/-! ### 4. Euclidean Lagrangian and Action Decomposition (Eqs. 9–13) -/

/-- Diffusion-induced Euclidean Lagrangian `ℒ(x, v) = (1/2)(v - b(x))² + (1/2) b'(x)` (Eq. 9). -/
@[expose] noncomputable def euclideanLagrangian1D (b : ℝ → ℝ) (x v : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (v - b x) ^ 2 + (1 / 2 : ℝ) * deriv b x

/-- Standard Euclidean Lagrangian `ℒ_st(x, v) = (1/2) v² + V(x)` (Eq. 13). -/
@[expose] noncomputable def standardEuclideanLagrangian1D (V : ℝ → ℝ) (x v : ℝ) : ℝ :=
  (1 / 2 : ℝ) * v ^ 2 + V x

/-- Expanded form `ℒ(x, v) = (1/2) v² - v b(x) + 𝒱(x)` (Eq. 9). -/
theorem euclideanLagrangian1D_eq_expanded (b : ℝ → ℝ) (x v : ℝ) :
    euclideanLagrangian1D b x v =
      (1 / 2 : ℝ) * v ^ 2 - v * b x + inducedFeynmanKacPotentialOfDrift1D b x := by
  simp only [euclideanLagrangian1D, inducedFeynmanKacPotentialOfDrift1D_apply]
  ring

/-- Euclidean action decomposition along a `C¹` path `x : ℝ → ℝ` under conservative drift
`b = -φ'` (`φ ∈ C²`):
`∫_0^t ℒ(x(τ), x'(τ)) dτ = φ(x(t)) - φ(x(0)) + ∫_0^t ℒ_st(x(τ), x'(τ)) dτ` (Eqs. 10–13). -/
theorem intervalIntegral_euclideanLagrangian1D_eq {φ x : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hx : ContDiff ℝ 1 x) (t : ℝ) :
    (∫ τ in (0 : ℝ)..t,
        euclideanLagrangian1D (fun y ↦ -deriv φ y) (x τ) (deriv x τ)) =
      (φ (x t) - φ (x 0)) +
        ∫ τ in (0 : ℝ)..t,
          standardEuclideanLagrangian1D (inducedFeynmanKacPotential1D φ) (x τ) (deriv x τ) := by
  have hdφ_cd : ContDiff ℝ 1 (deriv φ) := contDiff_two_contDiff_one_deriv hφ
  have hdφ_cont : Continuous (deriv φ) := hdφ_cd.continuous
  have hd2φ_cont : Continuous (deriv (deriv φ)) := hdφ_cd.continuous_deriv le_rfl
  have hx_cont : Continuous x := hx.continuous
  have hdx_cont : Continuous (deriv x) := hx.continuous_deriv le_rfl
  have hd_int : IntervalIntegrable (fun τ ↦ deriv φ (x τ) * deriv x τ)
      MeasureTheory.volume 0 t :=
    ((hdφ_cont.comp hx_cont).mul hdx_cont).intervalIntegrable 0 t
  have hftc : (∫ τ in (0 : ℝ)..t, deriv φ (x τ) * deriv x τ) = φ (x t) - φ (x 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun τ ↦ φ (x τ)) (f' := fun τ ↦ deriv φ (x τ) * deriv x τ)
      (fun τ _ ↦ HasDerivAt.comp τ
        ((hφ.differentiable (by decide)).differentiableAt.hasDerivAt)
        ((hx.differentiable one_ne_zero).differentiableAt.hasDerivAt))
      hd_int
  have hV_cont : Continuous (fun τ ↦ inducedFeynmanKacPotential1D φ (x τ)) := by
    unfold inducedFeynmanKacPotential1D
    exact continuous_const.mul
      (((hdφ_cont.comp hx_cont).pow 2).sub (hd2φ_cont.comp hx_cont))
  have hLst_int : IntervalIntegrable
      (fun τ ↦ standardEuclideanLagrangian1D (inducedFeynmanKacPotential1D φ) (x τ) (deriv x τ))
      MeasureTheory.volume 0 t := by
    unfold standardEuclideanLagrangian1D
    exact ((continuous_const.mul (hdx_cont.pow 2)).add hV_cont).intervalIntegrable 0 t
  have hpw : ∀ τ,
      euclideanLagrangian1D (fun y ↦ -deriv φ y) (x τ) (deriv x τ) =
        deriv φ (x τ) * deriv x τ +
          standardEuclideanLagrangian1D (inducedFeynmanKacPotential1D φ) (x τ) (deriv x τ) := by
    intro τ
    rw [euclideanLagrangian1D_eq_expanded, inducedFeynmanKacPotentialOfDrift1D_neg_deriv]
    simp only [standardEuclideanLagrangian1D]
    ring
  simp_rw [hpw]
  rw [intervalIntegral.integral_add hd_int hLst_int, hftc]

/-! ### 5. Exemplary Potentials: Shifted Harmonic Oscillator and Infinite Well (Eqs. 17–18) -/

/-- Downward-shifted harmonic potential `𝒱(x) = (1/2)(x² - 1)` (Eq. 17). -/
@[expose] noncomputable def shiftedHarmonicPotential (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x ^ 2 - 1)

/-- Normalized harmonic ground-state probability density `ρ_*(x) = π^{-1/2} exp(-x²)` (Eq. 17). -/
@[expose] noncomputable def harmonicGroundDensity (x : ℝ) : ℝ :=
  (Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2)

/-- `harmonicGroundDensity` is the Gibbs-Boltzmann density for `φ(x) = x² / 2` and `Z = √π`. -/
theorem harmonicGroundDensity_eq_gibbsBoltzmann (x : ℝ) :
    harmonicGroundDensity x =
      gibbsBoltzmannDensity1D (fun y ↦ y ^ 2 / 2) (Real.sqrt Real.pi) x := by
  simp only [harmonicGroundDensity, gibbsBoltzmannDensity1D_apply]
  congr 2
  ring

/-- `shiftedHarmonicPotential` is the induced Feynman-Kac potential of `φ(x) = x² / 2`. -/
theorem inducedFeynmanKacPotential1D_harmonic (x : ℝ) :
    inducedFeynmanKacPotential1D (fun y ↦ y ^ 2 / 2) x = shiftedHarmonicPotential x := by
  have hd1 : deriv (fun y : ℝ ↦ y ^ 2 / 2) = fun y ↦ y := by
    ext y
    simp [two_mul]
    ring
  have hd2 : deriv (fun y : ℝ ↦ y) x = 1 := deriv_id x
  rw [inducedFeynmanKacPotential1D_apply, hd1, hd2, shiftedHarmonicPotential]

/-- Total probability mass `∫_{-∞}^∞ ρ_*(x) dx = 1` for `harmonicGroundDensity` (Eq. 17). -/
theorem integral_harmonicGroundDensity :
    (∫ x : ℝ, harmonicGroundDensity x) = 1 := by
  unfold harmonicGroundDensity
  rw [MeasureTheory.integral_const_mul]
  have hg : (∫ x : ℝ, Real.exp (-x ^ 2)) = Real.sqrt Real.pi := by
    simpa using integral_gaussian (1 : ℝ)
  rw [hg]
  exact inv_mul_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne'

/-- Zero ground-state energy `H_harm(ρ_*^{1/2})(x) = 0` for the shifted harmonic oscillator. -/
theorem schrodingerHamiltonian1D_harmonic_ground_eq_zero (x : ℝ) :
    schrodingerHamiltonian1D shiftedHarmonicPotential
      (fun y ↦ Real.sqrt (harmonicGroundDensity y)) x = 0 := by
  have hφ : ContDiffAt ℝ 2 (fun y : ℝ ↦ y ^ 2 / 2) x :=
    ((contDiff_id.pow 2).div_const (2 : ℝ)).contDiffAt
  have hfun : (fun y ↦ Real.sqrt (harmonicGroundDensity y)) =
      fun y ↦ Real.sqrt (gibbsBoltzmannDensity1D (fun z ↦ z ^ 2 / 2) (Real.sqrt Real.pi) y) := by
    ext y; rw [harmonicGroundDensity_eq_gibbsBoltzmann]
  have hpot : shiftedHarmonicPotential =
      inducedFeynmanKacPotential1D (fun y ↦ y ^ 2 / 2) := by
    ext y; exact (inducedFeynmanKacPotential1D_harmonic y).symm
  rw [hfun, hpot]
  exact schrodingerHamiltonian1D_sqrt_gibbsBoltzmann_eq_zero hφ (Real.sqrt_pos.mpr Real.pi_pos)

/-- Negativity locus of the shifted harmonic potential: `𝒱(x) < 0 ↔ x ∈ (-1, 1)` (Eq. 17). -/
theorem shiftedHarmonicPotential_lt_zero_iff (x : ℝ) :
    shiftedHarmonicPotential x < 0 ↔ x ∈ Set.Ioo (-1 : ℝ) 1 := by
  simp only [shiftedHarmonicPotential, Set.mem_Ioo]
  constructor
  · intro h
    refine ⟨?_, ?_⟩ <;> nlinarith
  · rintro ⟨h1, h2⟩
    nlinarith

/-- Downward-shifted infinite well potential `𝒱(x) = -π² / 8` on `(-1, 1)` (Eq. 18). -/
@[expose] noncomputable def infiniteWellPotential (_ : ℝ) : ℝ :=
  -(Real.pi ^ 2 / 8)

/-- Normalized infinite-well ground-state density `ρ_*(x) = cos²(π x / 2)` on `(-1, 1)` (Eq. 18). -/
@[expose] noncomputable def infiniteWellGroundDensity (x : ℝ) : ℝ :=
  (Real.cos (Real.pi * x / 2)) ^ 2

/-- Normalization `∫_{-1}^1 cos²(π x / 2) dx = 1` for the infinite-well ground density (Eq. 18). -/
theorem integral_infiniteWellGroundDensity :
    (∫ x in (-1 : ℝ)..1, infiniteWellGroundDensity x) = 1 := by
  let F : ℝ → ℝ := fun x ↦ x / 2 + Real.sin (Real.pi * x) / (2 * Real.pi)
  have hF : ∀ x ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt F (infiniteWellGroundDensity x) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ ↦ y / 2) (1 / 2 : ℝ) x :=
      (hasDerivAt_id x).div_const (2 : ℝ)
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.pi * y) Real.pi x := by
      simpa using (hasDerivAt_id x).const_mul Real.pi
    have h3 : HasDerivAt (fun y : ℝ ↦ Real.sin (Real.pi * y) / (2 * Real.pi))
        ((Real.cos (Real.pi * x) * Real.pi) / (2 * Real.pi)) x :=
      ((Real.hasDerivAt_sin (Real.pi * x)).comp x h2).div_const (2 * Real.pi)
    convert h1.add h3 using 1
    simp only [infiniteWellGroundDensity]
    have hcos : (Real.cos (Real.pi * x / 2)) ^ 2 =
        1 / 2 + Real.cos (2 * (Real.pi * x / 2)) / 2 := Real.cos_sq (Real.pi * x / 2)
    have harg : 2 * (Real.pi * x / 2) = Real.pi * x := by ring
    rw [hcos, harg]
    field_simp [Real.pi_ne_zero]
  have hint : IntervalIntegrable infiniteWellGroundDensity MeasureTheory.volume (-1) 1 := by
    refine Continuous.intervalIntegrable ?_ (-1) 1
    unfold infiniteWellGroundDensity
    exact (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const 2)).pow 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp only [F, mul_one, mul_neg_one, Real.sin_pi, Real.sin_neg, neg_zero, zero_div, add_zero]
  ring

/-- On `(-1, 1)`, `ρ_*(x)^{1/2} = cos(π x / 2)` for `infiniteWellGroundDensity`. -/
theorem sqrt_infiniteWellGroundDensity_eq_cos {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    Real.sqrt (infiniteWellGroundDensity x) = Real.cos (Real.pi * x / 2) := by
  have hpos : 0 < Real.cos (Real.pi * x / 2) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · nlinarith [hx.1, Real.pi_pos]
    · nlinarith [hx.2, Real.pi_pos]
  simp only [infiniteWellGroundDensity, Real.sqrt_sq hpos.le]

/-- Zero ground-state energy `H_well(cos(π x / 2)) = 0` for the shifted infinite well (Eq. 18). -/
theorem schrodingerHamiltonian1D_infiniteWell_ground_eq_zero (x : ℝ) :
    schrodingerHamiltonian1D infiniteWellPotential (fun y ↦ Real.cos (Real.pi * y / 2)) x = 0 := by
  have hd1 : deriv (fun y : ℝ ↦ Real.cos (Real.pi * y / 2)) =
      fun y ↦ -(Real.pi / 2) * Real.sin (Real.pi * y / 2) := by
    ext y
    have hlin : HasDerivAt (fun z : ℝ ↦ Real.pi * z / 2) (Real.pi / 2) y := by
      simpa using ((hasDerivAt_id y).const_mul Real.pi).div_const (2 : ℝ)
    change deriv (Real.cos ∘ fun z : ℝ ↦ Real.pi * z / 2) y = _
    rw [((Real.hasDerivAt_cos (Real.pi * y / 2)).comp y hlin).deriv]
    ring
  have hd2 : deriv (fun y : ℝ ↦ -(Real.pi / 2) * Real.sin (Real.pi * y / 2)) x =
      -(Real.pi ^ 2 / 4) * Real.cos (Real.pi * x / 2) := by
    have hlin : HasDerivAt (fun z : ℝ ↦ Real.pi * z / 2) (Real.pi / 2) x := by
      simpa using ((hasDerivAt_id x).const_mul Real.pi).div_const (2 : ℝ)
    have hsin : HasDerivAt (fun z : ℝ ↦ -(Real.pi / 2) * Real.sin (Real.pi * z / 2))
        (-(Real.pi / 2) * (Real.cos (Real.pi * x / 2) * (Real.pi / 2))) x :=
      ((Real.hasDerivAt_sin (Real.pi * x / 2)).comp x hlin).const_mul (-(Real.pi / 2))
    rw [hsin.deriv]
    ring
  rw [schrodingerHamiltonian1D_apply, hd1, hd2, infiniteWellPotential]
  ring

/-- The infinite-well confining drift `b(x) = -(π/2) tan(π x / 2)` induces `𝒱(x) = -π² / 8`
on `(-1, 1)` (Section I.C, line 217). -/
theorem inducedFeynmanKacPotentialOfDrift1D_infiniteWell {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    inducedFeynmanKacPotentialOfDrift1D
      (fun y ↦ -(Real.pi / 2) * Real.tan (Real.pi * y / 2)) x =
      infiniteWellPotential x := by
  have hcos : Real.cos (Real.pi * x / 2) ≠ 0 := by
    refine (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne'
    · nlinarith [hx.1, Real.pi_pos]
    · nlinarith [hx.2, Real.pi_pos]
  have hlin : HasDerivAt (fun z : ℝ ↦ Real.pi * z / 2) (Real.pi / 2) x := by
    simpa using ((hasDerivAt_id x).const_mul Real.pi).div_const (2 : ℝ)
  have htan : HasDerivAt (fun z : ℝ ↦ -(Real.pi / 2) * Real.tan (Real.pi * z / 2))
      (-(Real.pi / 2) * (1 / (Real.cos (Real.pi * x / 2)) ^ 2 * (Real.pi / 2))) x :=
    ((Real.hasDerivAt_tan hcos).comp x hlin).const_mul (-(Real.pi / 2))
  rw [inducedFeynmanKacPotentialOfDrift1D_apply, htan.deriv, infiniteWellPotential]
  have hsec : 1 / (Real.cos (Real.pi * x / 2)) ^ 2 =
      1 + (Real.tan (Real.pi * x / 2)) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hcos]
    linarith [Real.sin_sq_add_cos_sq (Real.pi * x / 2)]
  calc
    (1 / 2 : ℝ) * ((-(Real.pi / 2) * Real.tan (Real.pi * x / 2)) ^ 2 +
        -(Real.pi / 2) * (1 / (Real.cos (Real.pi * x / 2)) ^ 2 * (Real.pi / 2)))
      = (1 / 2 : ℝ) * ((Real.pi / 2) ^ 2 * (Real.tan (Real.pi * x / 2)) ^ 2 -
          (Real.pi / 2) ^ 2 * (1 / (Real.cos (Real.pi * x / 2)) ^ 2)) := by ring
    _ = (1 / 2 : ℝ) * ((Real.pi / 2) ^ 2 * (Real.tan (Real.pi * x / 2)) ^ 2 -
          (Real.pi / 2) ^ 2 * (1 + (Real.tan (Real.pi * x / 2)) ^ 2)) := by rw [hsec]
    _ = -(Real.pi ^ 2 / 8) := by ring

end Papers.arxiv_2403_07164
