module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Athanasios E. Tzavaras, "Sustained
   Oscillations in Hyperbolic–Parabolic Systems", arXiv:2404.18457,
   https://arxiv.org/abs/2404.18457, DOI: https://doi.org/10.1007/s00205-024-01999-5. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Linear 1-D Hyperbolic–Parabolic Oscillations

Formalization of Sections 2.1 and 2.2 of `arXiv:2404.18457` (Tzavaras, 2024):
- 1-d linear thermoviscoelasticity in second-order (`lintve1`) and first-order (`lintve2`) forms,
  local energy balance, and periodic energy dissipation (`energy1`);
- Fourier-mode ansatz (`osc1`), ODE reduction (`ode1`, `ode2`), ODE energy dissipation,
  characteristic polynomial (`algeq1`), and Vieta relations;
- rigorous IVT-based $O(n^{-4})$ asymptotic expansions of all three eigenvalues (`asymev1`,
  `asymev2`, repaired `asymev3`) together with the Erratum 1 counterexample
  (`erratum_asymev3_counterexample`) showing that the printed $O(n^{-2})$ coefficient of $\rho_3(n)$
  in `asymev3` differs from the true coefficient;
- exact eigenvector $\xi_1(n)$ and exact oscillating solutions (`oscsol1`, `oscsol2`) with decay of
  $(u, u_t, \theta, \theta_x)$ and persistent oscillations of $(w, v_x, \theta_{xx})$;
- 1-d linear viscoelasticity (`linearvisc`–`exode4`), exact quadratic roots $\rho_\pm(n)$,
  asymptotic expansions, persistent stationary oscillations (`beh1`, `beh2`), and contrast with
  hyperbolic traveling waves (`exode4`).

All results use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2404_18457

open Asymptotics Complex Filter Matrix MeasureTheory Set Topology

/-! ### 1. 1-D Linear Thermoviscoelasticity (`lintve1`, `lintve2`, `energy1`) -/

/-- A complex-valued pair `(u, θ)` solves the 1-d linear thermoviscoelasticity system (`lintve1`):
`u_tt = λ u_xx + m θ_x + μ u_txx` and `θ_t = κ θ_xx + m u_xt`. -/
def IsLinearThermoVisco1DSol (lam m mu kappa : ℝ) (u theta : ℝ → ℝ → ℂ) : Prop :=
  ∀ t x : ℝ,
    deriv (fun s ↦ deriv (fun τ ↦ u τ x) s) t =
      (lam : ℂ) * deriv (fun y ↦ deriv (u t) y) x + (m : ℂ) * deriv (theta t) x +
      (mu : ℂ) * deriv (fun y ↦ deriv (fun z ↦ deriv (fun τ ↦ u τ z) t) y) x ∧
    deriv (fun τ ↦ theta τ x) t = (kappa : ℂ) * deriv (fun y ↦ deriv (theta t) y) x +
      (m : ℂ) * deriv (fun y ↦ deriv (fun τ ↦ u τ y) t) x

/-- Definitional unfolding lemma for `IsLinearThermoVisco1DSol`. -/
theorem isLinearThermoVisco1DSol_def (lam m mu kappa : ℝ) (u theta : ℝ → ℝ → ℂ) :
    IsLinearThermoVisco1DSol lam m mu kappa u theta ↔ ∀ t x : ℝ,
      deriv (fun s ↦ deriv (fun τ ↦ u τ x) s) t =
        (lam : ℂ) * deriv (fun y ↦ deriv (u t) y) x + (m : ℂ) * deriv (theta t) x +
        (mu : ℂ) * deriv (fun y ↦ deriv (fun z ↦ deriv (fun τ ↦ u τ z) t) y) x ∧
      deriv (fun τ ↦ theta τ x) t = (kappa : ℂ) * deriv (fun y ↦ deriv (theta t) y) x +
        (m : ℂ) * deriv (fun y ↦ deriv (fun τ ↦ u τ y) t) x := by rfl

/-- Real-valued solution of 1-d linear thermoviscoelasticity (`lintve1`). -/
def IsLinearThermoVisco1DSolReal (lam m mu kappa : ℝ) (u theta : ℝ → ℝ → ℝ) : Prop :=
  ∀ t x : ℝ,
    deriv (fun s ↦ deriv (fun τ ↦ u τ x) s) t = lam * deriv (fun y ↦ deriv (u t) y) x +
      m * deriv (theta t) x + mu * deriv (fun y ↦ deriv (fun z ↦ deriv (fun τ ↦ u τ z) t) y) x ∧
    deriv (fun τ ↦ theta τ x) t = kappa * deriv (fun y ↦ deriv (theta t) y) x +
      m * deriv (fun y ↦ deriv (fun τ ↦ u τ y) t) x

/-- Definitional unfolding lemma for `IsLinearThermoVisco1DSolReal`. -/
theorem isLinearThermoVisco1DSolReal_def (lam m mu kappa : ℝ) (u theta : ℝ → ℝ → ℝ) :
    IsLinearThermoVisco1DSolReal lam m mu kappa u theta ↔ ∀ t x : ℝ,
      deriv (fun s ↦ deriv (fun τ ↦ u τ x) s) t = lam * deriv (fun y ↦ deriv (u t) y) x +
        m * deriv (theta t) x + mu * deriv (fun y ↦ deriv (fun z ↦ deriv (fun τ ↦ u τ z) t) y) x ∧
      deriv (fun τ ↦ theta τ x) t = kappa * deriv (fun y ↦ deriv (theta t) y) x +
        m * deriv (fun y ↦ deriv (fun τ ↦ u τ y) t) x := by rfl

/-- First-order hyperbolic–parabolic form (`lintve2`) for `(w, v, θ)` with `w = u_x`, `v = u_t`. -/
def IsLinearThermoVisco1DFirstOrderSol (lam m mu kappa : ℝ) (w v theta : ℝ → ℝ → ℂ) : Prop :=
  ∀ t x : ℝ,
    deriv (fun τ ↦ w τ x) t = deriv (v t) x ∧
    deriv (fun τ ↦ v τ x) t = (lam : ℂ) * deriv (w t) x + (m : ℂ) * deriv (theta t) x +
      (mu : ℂ) * deriv (fun y ↦ deriv (v t) y) x ∧
    deriv (fun τ ↦ theta τ x) t =
      (m : ℂ) * deriv (v t) x + (kappa : ℂ) * deriv (fun y ↦ deriv (theta t) y) x

/-- Definitional unfolding lemma for `IsLinearThermoVisco1DFirstOrderSol`. -/
theorem isLinearThermoVisco1DFirstOrderSol_def (lam m mu kappa : ℝ) (w v theta : ℝ → ℝ → ℂ) :
    IsLinearThermoVisco1DFirstOrderSol lam m mu kappa w v theta ↔ ∀ t x : ℝ,
      deriv (fun τ ↦ w τ x) t = deriv (v t) x ∧
      deriv (fun τ ↦ v τ x) t = (lam : ℂ) * deriv (w t) x + (m : ℂ) * deriv (theta t) x +
        (mu : ℂ) * deriv (fun y ↦ deriv (v t) y) x ∧
      deriv (fun τ ↦ theta τ x) t =
        (m : ℂ) * deriv (v t) x + (kappa : ℂ) * deriv (fun y ↦ deriv (theta t) y) x := by rfl

/-- Equivalence between (`lintve1`) and (`lintve2`) with `w = ∂_x u`, `v = ∂_t u`, assuming
equality of mixed partials `∂_t ∂_x u = ∂_x ∂_t u`. -/
theorem isLinearThermoVisco1DSol_iff_firstOrder {lam m mu kappa : ℝ} {u theta : ℝ → ℝ → ℂ}
    (hmixed : ∀ t x, deriv (fun τ ↦ deriv (u τ) x) t = deriv (fun y ↦ deriv (fun τ ↦ u τ y) t) x) :
    IsLinearThermoVisco1DSol lam m mu kappa u theta ↔
      IsLinearThermoVisco1DFirstOrderSol lam m mu kappa
        (fun t x ↦ deriv (u t) x) (fun t x ↦ deriv (fun τ ↦ u τ x) t) theta :=
  ⟨fun h t x ↦ ⟨hmixed t x, (h t x).1, by rw [add_comm]; exact (h t x).2⟩,
   fun h t x ↦ ⟨(h t x).2.1, by rw [add_comm]; exact (h t x).2.2⟩⟩

/-- Local energy density `½ u_t² + (λ/2) u_x² + ½ θ²` for real-valued 1-d thermoviscoelasticity. -/
noncomputable def energyDensity1D (lam : ℝ) (u theta : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  (deriv (fun τ ↦ u τ x) t) ^ 2 / 2 + lam * (deriv (u t) x) ^ 2 / 2 + (theta t x) ^ 2 / 2

/-- Definitional evaluation lemma for `energyDensity1D`. -/
@[simp] theorem energyDensity1D_apply (lam : ℝ) (u theta : ℝ → ℝ → ℝ) (t x : ℝ) :
    energyDensity1D lam u theta t x = (deriv (fun τ ↦ u τ x) t) ^ 2 / 2 +
      lam * (deriv (u t) x) ^ 2 / 2 + (theta t x) ^ 2 / 2 := by rfl

/-- Local energy flux `u_t (λ u_x + m θ + μ u_xt) + κ θ θ_x` for 1-d thermoviscoelasticity. -/
noncomputable def energyFlux1D (lam m mu kappa : ℝ) (u theta : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun τ ↦ u τ x) t * (lam * deriv (u t) x + m * theta t x +
    mu * deriv (fun y ↦ deriv (fun τ ↦ u τ y) t) x) + kappa * theta t x * deriv (theta t) x

/-- Definitional evaluation lemma for `energyFlux1D`. -/
@[simp] theorem energyFlux1D_apply (lam m mu kappa : ℝ) (u theta : ℝ → ℝ → ℝ) (t x : ℝ) :
    energyFlux1D lam m mu kappa u theta t x = deriv (fun τ ↦ u τ x) t * (lam * deriv (u t) x +
      m * theta t x + mu * deriv (fun y ↦ deriv (fun τ ↦ u τ y) t) x) +
      kappa * theta t x * deriv (theta t) x := by rfl

/-- Local energy balance identity for smooth real-valued solutions of (`lintve1`):
`∂_t e = ∂_x F - κ (∂_x θ)² - μ (∂_x ∂_t u)²`. -/
theorem energy_balance_local_1D {lam m mu kappa : ℝ} {u theta : ℝ → ℝ → ℝ}
    (hsol : IsLinearThermoVisco1DSolReal lam m mu kappa u theta) (t x : ℝ)
    (hmixed : deriv (fun τ ↦ deriv (u τ) x) t = deriv (fun y ↦ deriv (fun τ ↦ u τ y) t) x)
    (hut_t : DifferentiableAt ℝ (fun τ ↦ deriv (fun s ↦ u s x) τ) t)
    (hux_t : DifferentiableAt ℝ (fun τ ↦ deriv (u τ) x) t)
    (hth_t : DifferentiableAt ℝ (fun τ ↦ theta τ x) t)
    (hut_x : DifferentiableAt ℝ (fun y ↦ deriv (fun τ ↦ u τ y) t) x)
    (hux_x : DifferentiableAt ℝ (fun y ↦ deriv (u t) y) x)
    (huxt_x : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ deriv (fun τ ↦ u τ z) t) y) x)
    (hth_x : DifferentiableAt ℝ (theta t) x)
    (hthx_x : DifferentiableAt ℝ (fun y ↦ deriv (theta t) y) x) :
    deriv (fun τ ↦ energyDensity1D lam u theta τ x) t =
      deriv (fun y ↦ energyFlux1D lam m mu kappa u theta t y) x -
      kappa * (deriv (theta t) x) ^ 2 -
      mu * (deriv (fun y ↦ deriv (fun τ ↦ u τ y) t) x) ^ 2 := by
  have hlhs : deriv (fun τ ↦ energyDensity1D lam u theta τ x) t = _ :=
    ((((hut_t.hasDerivAt.pow 2).div_const 2).add
      (((hux_t.hasDerivAt.pow 2).const_mul lam).div_const 2)).add
      ((hth_t.hasDerivAt.pow 2).div_const 2)).deriv
  have hS := ((hux_x.hasDerivAt.const_mul lam).add (hth_x.hasDerivAt.const_mul m)).add
    (huxt_x.hasDerivAt.const_mul mu)
  have hrhs : deriv (fun y ↦ energyFlux1D lam m mu kappa u theta t y) x = _ :=
    ((hut_x.hasDerivAt.mul hS).add
      ((hth_x.hasDerivAt.const_mul kappa).mul hthx_x.hasDerivAt)).deriv
  obtain ⟨hu, hth⟩ := hsol t x
  rw [hlhs, hrhs, hu, hth, hmixed]; simp only [Pi.add_apply]; ring

/-- Integrated periodic energy dissipation identity (`energy1`): if the local energy flux agrees
at the endpoints `a` and `b` and the energy density satisfies Leibniz differentiation under the
integral sign, then `d/dt ∫_a^b e(t, x) dx + ∫_a^b (κ θ_x² + μ u_xt²) dx = 0`. -/
theorem energy_dissipation_periodic_1D {lam m mu kappa a b t : ℝ} {u theta : ℝ → ℝ → ℝ}
    (hbal : ∀ x ∈ uIcc a b,
      deriv (fun τ ↦ energyDensity1D lam u theta τ x) t =
        deriv (fun y ↦ energyFlux1D lam m mu kappa u theta t y) x -
        kappa * (deriv (theta t) x) ^ 2 - mu * (deriv (fun y ↦ deriv (fun τ ↦ u τ y) t) x) ^ 2)
    (hleib : HasDerivAt (fun τ ↦ ∫ x in a..b, energyDensity1D lam u theta τ x)
      (∫ x in a..b, deriv (fun τ ↦ energyDensity1D lam u theta τ x) t) t)
    (hFdiff : ∀ x ∈ uIcc a b, HasDerivAt (fun y ↦ energyFlux1D lam m mu kappa u theta t y)
        (deriv (fun y ↦ energyFlux1D lam m mu kappa u theta t y) x) x)
    (hFint : IntervalIntegrable
      (fun x ↦ deriv (fun y ↦ energyFlux1D lam m mu kappa u theta t y) x) volume a b)
    (hDint : IntervalIntegrable (fun x ↦ kappa * (deriv (theta t) x) ^ 2 +
        mu * (deriv (fun y ↦ deriv (fun τ ↦ u τ y) t) x) ^ 2) volume a b)
    (hbc : energyFlux1D lam m mu kappa u theta t b = energyFlux1D lam m mu kappa u theta t a) :
    deriv (fun τ ↦ ∫ x in a..b, energyDensity1D lam u theta τ x) t +
      ∫ x in a..b, (kappa * (deriv (theta t) x) ^ 2 +
        mu * (deriv (fun y ↦ deriv (fun τ ↦ u τ y) t) x) ^ 2) = 0 := by
  rw [hleib.deriv]
  have hcongr : ∫ x in a..b, deriv (fun τ ↦ energyDensity1D lam u theta τ x) t =
      ∫ x in a..b, (deriv (fun y ↦ energyFlux1D lam m mu kappa u theta t y) x -
        (kappa * (deriv (theta t) x) ^ 2 + mu * (deriv (fun y ↦ deriv (fun τ ↦ u τ y) t) x) ^ 2)) :=
    intervalIntegral.integral_congr fun x hx ↦ by rw [hbal x hx]; ring
  rw [hcongr, intervalIntegral.integral_sub hFint hDint,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hFdiff hFint, hbc]; ring

/-! ### 2. Fourier-Mode Ansatz (`osc1`) and ODE Reduction (`ode1`, `ode2`) -/

/-- Complex Fourier-mode displacement ansatz `u(t, x) = (1/n) a(t) e^{i n x}` (`osc1`). -/
noncomputable def ansatzU (n : ℕ) (a : ℝ → ℂ) (t x : ℝ) : ℂ :=
  ((n : ℂ)⁻¹) * a t * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))

/-- Definitional evaluation lemma for `ansatzU`. -/
@[simp] theorem ansatzU_apply (n : ℕ) (a : ℝ → ℂ) (t x : ℝ) :
    ansatzU n a t x = ((n : ℂ)⁻¹) * a t * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) := by
  rfl

/-- Complex Fourier-mode temperature ansatz `θ(t, x) = -i b(t) e^{i n x}` (`osc1`). -/
noncomputable def ansatzTheta (n : ℕ) (b : ℝ → ℂ) (t x : ℝ) : ℂ :=
  -Complex.I * b t * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))

/-- Definitional evaluation lemma for `ansatzTheta`. -/
@[simp] theorem ansatzTheta_apply (n : ℕ) (b : ℝ → ℂ) (t x : ℝ) :
    ansatzTheta n b t x = -Complex.I * b t * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) := by rfl

/-- The complex-valued amplitude ODE system (`ode1`):
`a'' = -λ n² a + m n² b - μ n² a'`, `b' = -κ n² b - m a'`. -/
def IsODE1DSol (lam m mu kappa : ℝ) (n : ℕ) (a b : ℝ → ℂ) : Prop :=
  ∀ t : ℝ,
    deriv (deriv a) t =
      -(lam : ℂ) * (n : ℂ) ^ 2 * a t + (m : ℂ) * (n : ℂ) ^ 2 * b t -
      (mu : ℂ) * (n : ℂ) ^ 2 * deriv a t ∧
    deriv b t = -(kappa : ℂ) * (n : ℂ) ^ 2 * b t - (m : ℂ) * deriv a t

/-- Definitional unfolding lemma for `IsODE1DSol`. -/
theorem isODE1DSol_def (lam m mu kappa : ℝ) (n : ℕ) (a b : ℝ → ℂ) :
    IsODE1DSol lam m mu kappa n a b ↔
      ∀ t : ℝ,
        deriv (deriv a) t =
          -(lam : ℂ) * (n : ℂ) ^ 2 * a t + (m : ℂ) * (n : ℂ) ^ 2 * b t -
          (mu : ℂ) * (n : ℂ) ^ 2 * deriv a t ∧
        deriv b t = -(kappa : ℂ) * (n : ℂ) ^ 2 * b t - (m : ℂ) * deriv a t := by rfl

/-- Real-valued amplitude ODE system (`ode1`). -/
def IsODE1DSolReal (lam m mu kappa : ℝ) (n : ℕ) (a b : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    deriv (deriv a) t =
      -lam * (n : ℝ) ^ 2 * a t + m * (n : ℝ) ^ 2 * b t - mu * (n : ℝ) ^ 2 * deriv a t ∧
    deriv b t = -kappa * (n : ℝ) ^ 2 * b t - m * deriv a t

/-- Definitional unfolding lemma for `IsODE1DSolReal`. -/
theorem isODE1DSolReal_def (lam m mu kappa : ℝ) (n : ℕ) (a b : ℝ → ℝ) :
    IsODE1DSolReal lam m mu kappa n a b ↔
      ∀ t : ℝ,
        deriv (deriv a) t =
          -lam * (n : ℝ) ^ 2 * a t + m * (n : ℝ) ^ 2 * b t - mu * (n : ℝ) ^ 2 * deriv a t ∧
        deriv b t = -kappa * (n : ℝ) ^ 2 * b t - m * deriv a t := by rfl

private theorem hasDerivAt_cexp_I_mul_nat (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * (y : ℂ)))
      (Complex.I * (n : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) x := by
  simpa [mul_comm] using
    ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (Complex.I * (n : ℂ))).cexp

private theorem deriv_ansatzU_t {n : ℕ} {a : ℝ → ℂ} (ha : Differentiable ℝ a) (t x : ℝ) :
    deriv (fun τ ↦ ansatzU n a τ x) t =
      ((n : ℂ)⁻¹) * deriv a t * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) :=
  (((ha t).hasDerivAt.const_mul _).mul_const _).deriv

private theorem deriv_ansatzU_tt {n : ℕ} {a : ℝ → ℂ} (ha : Differentiable ℝ a)
    (ha' : Differentiable ℝ (deriv a)) (t x : ℝ) :
    deriv (fun s ↦ deriv (fun τ ↦ ansatzU n a τ x) s) t =
      ((n : ℂ)⁻¹) * deriv (deriv a) t * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) := by
  simp_rw [deriv_ansatzU_t ha]; exact (((ha' t).hasDerivAt.const_mul _).mul_const _).deriv

private theorem deriv_ansatzU_x {n : ℕ} (hn : n ≠ 0) (a : ℝ → ℂ) (t x : ℝ) :
    deriv (ansatzU n a t) x = Complex.I * a t * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hd : deriv (ansatzU n a t) x = _ :=
    ((hasDerivAt_cexp_I_mul_nat n x).const_mul ((n : ℂ)⁻¹ * a t)).deriv
  rw [hd]; field_simp [hn']

private theorem deriv_ansatzU_xx {n : ℕ} (hn : n ≠ 0) (a : ℝ → ℂ) (t x : ℝ) :
    deriv (fun y ↦ deriv (ansatzU n a t) y) x =
      -(n : ℂ) * a t * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) := by
  simp_rw [deriv_ansatzU_x hn]
  rw [((hasDerivAt_cexp_I_mul_nat n x).const_mul (Complex.I * a t)).deriv]
  ring_nf; rw [Complex.I_sq]; ring

private theorem deriv_ansatzU_xt {n : ℕ} (hn : n ≠ 0) {a : ℝ → ℂ} (ha : Differentiable ℝ a)
    (t x : ℝ) : deriv (fun y ↦ deriv (fun τ ↦ ansatzU n a τ y) t) x =
      Complex.I * deriv a t * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp_rw [deriv_ansatzU_t ha]
  rw [((hasDerivAt_cexp_I_mul_nat n x).const_mul ((n : ℂ)⁻¹ * deriv a t)).deriv]; field_simp [hn']

private theorem deriv_ansatzU_txx {n : ℕ} (hn : n ≠ 0) {a : ℝ → ℂ} (ha : Differentiable ℝ a)
    (t x : ℝ) : deriv (fun y ↦ deriv (fun z ↦ deriv (fun τ ↦ ansatzU n a τ z) t) y) x =
      -(n : ℂ) * deriv a t * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) := by
  simp_rw [deriv_ansatzU_xt hn ha]
  rw [((hasDerivAt_cexp_I_mul_nat n x).const_mul (Complex.I * deriv a t)).deriv]
  ring_nf; rw [Complex.I_sq]; ring

private theorem deriv_ansatzTheta_t {n : ℕ} {b : ℝ → ℂ} (hb : Differentiable ℝ b) (t x : ℝ) :
    deriv (fun τ ↦ ansatzTheta n b τ x) t =
      -Complex.I * deriv b t * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) :=
  (((hb t).hasDerivAt.const_mul _).mul_const _).deriv

private theorem deriv_ansatzTheta_x (n : ℕ) (b : ℝ → ℂ) (t x : ℝ) :
    deriv (ansatzTheta n b t) x = (n : ℂ) * b t * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) := by
  have hd : deriv (ansatzTheta n b t) x = _ :=
    ((hasDerivAt_cexp_I_mul_nat n x).const_mul (-Complex.I * b t)).deriv
  rw [hd]; ring_nf; rw [Complex.I_sq]; ring

private theorem deriv_ansatzTheta_xx (n : ℕ) (b : ℝ → ℂ) (t x : ℝ) :
    deriv (fun y ↦ deriv (ansatzTheta n b t) y) x =
      Complex.I * (n : ℂ) ^ 2 * b t * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) := by
  simp_rw [deriv_ansatzTheta_x n]
  rw [((hasDerivAt_cexp_I_mul_nat n x).const_mul ((n : ℂ) * b t)).deriv]; ring

/-- The Fourier-mode ansatz (`osc1`) solves (`lintve1`) if and only if the amplitude pair `(a, b)`
solves the ODE system (`ode1`), for any mode number `n ≠ 0`. -/
theorem ansatz_solves_lintve1_iff_ode1 {lam m mu kappa : ℝ} {n : ℕ} (hn : n ≠ 0)
    {a b : ℝ → ℂ} (ha : Differentiable ℝ a) (ha' : Differentiable ℝ (deriv a))
    (hb : Differentiable ℝ b) :
    IsLinearThermoVisco1DSol lam m mu kappa (ansatzU n a) (ansatzTheta n b) ↔
      IsODE1DSol lam m mu kappa n a b := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  constructor
  · intro h t; obtain ⟨hu, hth⟩ := h t 0
    rw [deriv_ansatzU_tt ha ha', deriv_ansatzU_xx hn, deriv_ansatzTheta_x,
      deriv_ansatzU_txx hn ha] at hu
    rw [deriv_ansatzTheta_t hb, deriv_ansatzTheta_xx, deriv_ansatzU_xt hn ha] at hth
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hu hth
    refine ⟨?_, ?_⟩
    · have hmul := congr_arg (fun z ↦ (n : ℂ) * z) hu
      field_simp [hn'] at hmul; linear_combination hmul
    · have hmul := congr_arg (fun z ↦ Complex.I * z) hth
      ring_nf at hmul; rw [Complex.I_sq] at hmul; linear_combination hmul
  · intro h t x; obtain ⟨ha_eq, hb_eq⟩ := h t
    exact ⟨by rw [deriv_ansatzU_tt ha ha', deriv_ansatzU_xx hn, deriv_ansatzTheta_x,
        deriv_ansatzU_txx hn ha, ha_eq]; field_simp [hn']; ring,
      by rw [deriv_ansatzTheta_t hb, deriv_ansatzTheta_xx, deriv_ansatzU_xt hn ha, hb_eq]; ring⟩

private theorem isLinearThermoVisco1DSol_comp_clm (L : ℂ →L[ℝ] ℝ) {lam m mu kappa : ℝ}
    {u theta : ℝ → ℝ → ℂ} (hsol : IsLinearThermoVisco1DSol lam m mu kappa u theta)
    (hut : ∀ t x, DifferentiableAt ℝ (fun τ ↦ u τ x) t)
    (hutt : ∀ t x, DifferentiableAt ℝ (fun s ↦ deriv (fun τ ↦ u τ x) s) t)
    (hux : ∀ t x, DifferentiableAt ℝ (u t) x)
    (huxx : ∀ t x, DifferentiableAt ℝ (fun y ↦ deriv (u t) y) x)
    (huxt : ∀ t x, DifferentiableAt ℝ (fun y ↦ deriv (fun τ ↦ u τ y) t) x)
    (hutxx : ∀ t x, DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ deriv (fun τ ↦ u τ z) t) y) x)
    (htht : ∀ t x, DifferentiableAt ℝ (fun τ ↦ theta τ x) t)
    (hthx : ∀ t x, DifferentiableAt ℝ (theta t) x)
    (hthxx : ∀ t x, DifferentiableAt ℝ (fun y ↦ deriv (theta t) y) x) :
    IsLinearThermoVisco1DSolReal lam m mu kappa
      (fun t x ↦ L (u t x)) (fun t x ↦ L (theta t x)) := by
  have hd : ∀ {f : ℝ → ℂ} {x : ℝ}, DifferentiableAt ℝ f x →
      deriv (fun y ↦ L (f y)) x = L (deriv f x) :=
    fun hf ↦ (L.hasFDerivAt.comp_hasDerivAt _ hf.hasDerivAt).deriv
  have hsmul : ∀ (r : ℝ) (z : ℂ), L ((r : ℂ) * z) = r * L z := fun r z ↦ by
    simpa [Complex.real_smul] using L.map_smul r z
  intro t x; obtain ⟨hu, hth⟩ := hsol t x
  have h1 : (fun s ↦ deriv (fun τ ↦ L (u τ x)) s) = _ := funext fun s ↦ hd (hut s x)
  have h2 : (fun y ↦ deriv (fun z ↦ L (u t z)) y) = _ := funext fun y ↦ hd (hux t y)
  have h3 : (fun y ↦ deriv (fun τ ↦ L (u τ y)) t) = _ := funext fun y ↦ hd (hut t y)
  have h4 : (fun y ↦ deriv (fun z ↦ deriv (fun τ ↦ L (u τ z)) t) y) =
      fun y ↦ L (deriv (fun z ↦ deriv (fun τ ↦ u τ z) t) y) :=
    funext fun y ↦ by rw [h3]; exact hd (huxt t y)
  have h5 : (fun y ↦ deriv (fun z ↦ L (theta t z)) y) = _ := funext fun y ↦ hd (hthx t y)
  exact ⟨by rw [h1, hd (hutt t x), h2, hd (huxx t x), hd (hthx t x), h4, hd (hutxx t x), hu,
      map_add, map_add, hsmul, hsmul, hsmul],
    by rw [hd (htht t x), h5, hd (hthxx t x), h3, hd (huxt t x), hth, map_add, hsmul, hsmul]⟩

/-- Real and imaginary parts of a smooth complex solution of (`lintve1`) are real-valued solutions
of (`lintve1`). -/
theorem isLinearThermoVisco1DSol_re_im {lam m mu kappa : ℝ} {u theta : ℝ → ℝ → ℂ}
    (hsol : IsLinearThermoVisco1DSol lam m mu kappa u theta)
    (hut : ∀ t x, DifferentiableAt ℝ (fun τ ↦ u τ x) t)
    (hutt : ∀ t x, DifferentiableAt ℝ (fun s ↦ deriv (fun τ ↦ u τ x) s) t)
    (hux : ∀ t x, DifferentiableAt ℝ (u t) x)
    (huxx : ∀ t x, DifferentiableAt ℝ (fun y ↦ deriv (u t) y) x)
    (huxt : ∀ t x, DifferentiableAt ℝ (fun y ↦ deriv (fun τ ↦ u τ y) t) x)
    (hutxx : ∀ t x, DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ deriv (fun τ ↦ u τ z) t) y) x)
    (htht : ∀ t x, DifferentiableAt ℝ (fun τ ↦ theta τ x) t)
    (hthx : ∀ t x, DifferentiableAt ℝ (theta t) x)
    (hthxx : ∀ t x, DifferentiableAt ℝ (fun y ↦ deriv (theta t) y) x) :
    IsLinearThermoVisco1DSolReal lam m mu kappa (fun t x ↦ (u t x).re) (fun t x ↦ (theta t x).re) ∧
    IsLinearThermoVisco1DSolReal lam m mu kappa (fun t x ↦ (u t x).im)
      (fun t x ↦ (theta t x).im) :=
  ⟨isLinearThermoVisco1DSol_comp_clm Complex.reCLM hsol hut hutt hux huxx huxt hutxx htht hthx
    hthxx,
   isLinearThermoVisco1DSol_comp_clm Complex.imCLM hsol hut hutt hux huxx huxt hutxx htht hthx
    hthxx⟩

/-- Energy dissipation identity for real-valued solutions of the Fourier-mode ODE (`ode1`):
`d/dt (½ a'² + (λ n²/2) a² + (n²/2) b²) + μ n² a'² + κ n⁴ b² = 0`. -/
theorem ode1_energy_dissipation {lam m mu kappa : ℝ} {n : ℕ} {a b : ℝ → ℝ}
    (hsol : IsODE1DSolReal lam m mu kappa n a b) (t : ℝ)
    (ha : DifferentiableAt ℝ a t) (ha' : DifferentiableAt ℝ (deriv a) t)
    (hb : DifferentiableAt ℝ b t) :
    deriv (fun τ ↦ (deriv a τ) ^ 2 / 2 + lam * (n : ℝ) ^ 2 * (a τ) ^ 2 / 2 +
      (n : ℝ) ^ 2 * (b τ) ^ 2 / 2) t +
    mu * (n : ℝ) ^ 2 * (deriv a t) ^ 2 + kappa * (n : ℝ) ^ 4 * (b t) ^ 2 = 0 := by
  have hd : deriv (fun τ ↦ (deriv a τ) ^ 2 / 2 + lam * (n : ℝ) ^ 2 * (a τ) ^ 2 / 2 +
      (n : ℝ) ^ 2 * (b τ) ^ 2 / 2) t =
      2 * deriv a t ^ (2 - 1) * deriv (deriv a) t / 2 +
      lam * (n : ℝ) ^ 2 * (2 * a t ^ (2 - 1) * deriv a t) / 2 +
      (n : ℝ) ^ 2 * (2 * b t ^ (2 - 1) * deriv b t) / 2 :=
    ((((ha'.hasDerivAt.pow 2).div_const 2).add
      (((ha.hasDerivAt.pow 2).const_mul (lam * (n : ℝ) ^ 2)).div_const 2)).add
      (((hb.hasDerivAt.pow 2).const_mul ((n : ℝ) ^ 2)).div_const 2)).deriv
  obtain ⟨ha_eq, hb_eq⟩ := hsol t
  rw [hd, ha_eq, hb_eq]; ring

/-- The `3 × 3` first-order coefficient matrix `A(n)` of (`ode2`). -/
def systemMatrix1D (lam m mu kappa : ℝ) (n : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 0;
     -lam * (n : ℝ) ^ 2, -mu * (n : ℝ) ^ 2, m * (n : ℝ) ^ 2;
     0, -m, -kappa * (n : ℝ) ^ 2]

/-- Definitional unfolding lemma for `systemMatrix1D`. -/
theorem systemMatrix1D_def (lam m mu kappa : ℝ) (n : ℕ) :
    systemMatrix1D lam m mu kappa n =
      !![0, 1, 0; -lam * (n : ℝ) ^ 2, -mu * (n : ℝ) ^ 2, m * (n : ℝ) ^ 2;
         0, -m, -kappa * (n : ℝ) ^ 2] := by rfl

/-- Characteristic polynomial `det(ρ I - A(n))` (`algeq1`). -/
def charPoly1D (lam m mu kappa : ℝ) (n : ℕ) (ρ : ℝ) : ℝ :=
  ρ ^ 3 + (kappa + mu) * (n : ℝ) ^ 2 * ρ ^ 2 +
  (kappa * mu * (n : ℝ) ^ 4 + (lam + m ^ 2) * (n : ℝ) ^ 2) * ρ + kappa * lam * (n : ℝ) ^ 4

/-- Definitional evaluation lemma for `charPoly1D`. -/
@[simp] theorem charPoly1D_apply (lam m mu kappa : ℝ) (n : ℕ) (ρ : ℝ) :
    charPoly1D lam m mu kappa n ρ =
      ρ ^ 3 + (kappa + mu) * (n : ℝ) ^ 2 * ρ ^ 2 +
      (kappa * mu * (n : ℝ) ^ 4 + (lam + m ^ 2) * (n : ℝ) ^ 2) * ρ +
      kappa * lam * (n : ℝ) ^ 4 := by rfl

/-- `det(ρ I - A(n)) = charPoly1D lam m mu kappa n ρ` (`algeq1`). -/
theorem charPoly1D_eq_det (lam m mu kappa : ℝ) (n : ℕ) (ρ : ℝ) :
    (Matrix.scalar (Fin 3) ρ - systemMatrix1D lam m mu kappa n).det =
      charPoly1D lam m mu kappa n ρ := by
  rw [systemMatrix1D_def, charPoly1D_apply, Matrix.det_fin_three]; simp [Matrix.scalar_apply]; ring

/-- Vieta relations for the three roots `ρ₁, ρ₂, ρ₃` of `charPoly1D` (eq. (2.9)). -/
theorem vieta_relations_1D {lam m mu kappa ρ₁ ρ₂ ρ₃ : ℝ} {n : ℕ}
    (hfac : ∀ ρ : ℝ, charPoly1D lam m mu kappa n ρ = (ρ - ρ₁) * (ρ - ρ₂) * (ρ - ρ₃)) :
    ρ₁ + ρ₂ + ρ₃ = -(kappa + mu) * (n : ℝ) ^ 2 ∧
    ρ₁ * ρ₂ + ρ₂ * ρ₃ + ρ₃ * ρ₁ = kappa * mu * (n : ℝ) ^ 4 + (lam + m ^ 2) * (n : ℝ) ^ 2 ∧
    ρ₁ * ρ₂ * ρ₃ = -kappa * lam * (n : ℝ) ^ 4 := by
  have h0 := hfac 0; have h1 := hfac 1; have hm1 := hfac (-1); have h2 := hfac 2
  simp only [charPoly1D_apply] at h0 h1 hm1 h2
  exact ⟨by linarith [h1, hm1, h0], by linarith [h1, hm1, h0, h2], by linarith [h0]⟩

/-! ### 3. Asymptotic Eigenvalue Expansions (`asymev1`, `asymev2`, `asymev3`) and Erratum 1 -/

/-- Leading `O(1)` term `r₁¹ = -λ/μ` in the expansion of `ρ₁(n)`. -/
noncomputable def r1Coeff1 (lam mu : ℝ) : ℝ := -lam / mu

/-- Definitional formula for `r1Coeff1`. -/
@[simp] theorem r1Coeff1_apply (lam mu : ℝ) : r1Coeff1 lam mu = -lam / mu := by rfl

/-- The `O(n⁻²)` coefficient `r₁² = -(λ/(κ μ²))(κ λ/μ - m²)` in (`asymev1`). -/
noncomputable def r1Coeff2 (lam m mu kappa : ℝ) : ℝ :=
  -(lam / (kappa * mu ^ 2)) * (kappa * lam / mu - m ^ 2)

/-- Definitional formula for `r1Coeff2`. -/
@[simp] theorem r1Coeff2_apply (lam m mu kappa : ℝ) :
    r1Coeff2 lam m mu kappa = -(lam / (kappa * mu ^ 2)) * (kappa * lam / mu - m ^ 2) := by rfl

/-- The `O(1)` coefficient `r₂¹ = -m²/(μ - κ)` in (`asymev2`). -/
noncomputable def r2Coeff1 (m mu kappa : ℝ) : ℝ := -m ^ 2 / (mu - kappa)

/-- Definitional formula for `r2Coeff1`. -/
@[simp] theorem r2Coeff1_apply (m mu kappa : ℝ) : r2Coeff1 m mu kappa = -m ^ 2 / (mu - kappa) := by
  rfl

/-- The `O(n⁻²)` coefficient `r₂²` in (`asymev2`). -/
noncomputable def r2Coeff2 (lam m mu kappa : ℝ) : ℝ :=
  -(m ^ 2 / (kappa * (mu - kappa) ^ 2)) * (lam + kappa * m ^ 2 / (mu - kappa))

/-- Definitional formula for `r2Coeff2`. -/
@[simp] theorem r2Coeff2_apply (lam m mu kappa : ℝ) :
    r2Coeff2 lam m mu kappa =
      -(m ^ 2 / (kappa * (mu - kappa) ^ 2)) * (lam + kappa * m ^ 2 / (mu - kappa)) := by rfl

/-- The `O(1)` coefficient `r₃¹ = λ/μ + m²/(μ - κ)` in (`asymev3`). -/
noncomputable def r3Coeff1 (lam m mu kappa : ℝ) : ℝ := lam / mu + m ^ 2 / (mu - kappa)

/-- Definitional formula for `r3Coeff1`. -/
@[simp] theorem r3Coeff1_apply (lam m mu kappa : ℝ) :
    r3Coeff1 lam m mu kappa = lam / mu + m ^ 2 / (mu - kappa) := by rfl

/-- The repaired `O(n⁻²)` coefficient `r₃² = (λ/μ + m²/(μ-κ))(λ/μ² + m²/(μ-κ)²)` for (`asymev3`). -/
noncomputable def r3Coeff2 (lam m mu kappa : ℝ) : ℝ :=
  (lam / mu + m ^ 2 / (mu - kappa)) * (lam / mu ^ 2 + m ^ 2 / (mu - kappa) ^ 2)

/-- Definitional formula for `r3Coeff2`. -/
@[simp] theorem r3Coeff2_apply (lam m mu kappa : ℝ) :
    r3Coeff2 lam m mu kappa =
      (lam / mu + m ^ 2 / (mu - kappa)) * (lam / mu ^ 2 + m ^ 2 / (mu - kappa) ^ 2) := by rfl

/-- The printed `O(n⁻²)` coefficient in (`asymev3`) of the paper (Erratum 1). -/
noncomputable def r3Coeff2Paper (lam m mu kappa : ℝ) : ℝ :=
  (lam / mu + m ^ 2 / (mu - kappa)) * (lam / mu ^ 2 + kappa * m ^ 2 / (mu - kappa))

/-- Definitional formula for `r3Coeff2Paper`. -/
@[simp] theorem r3Coeff2Paper_apply (lam m mu kappa : ℝ) :
    r3Coeff2Paper lam m mu kappa =
      (lam / mu + m ^ 2 / (mu - kappa)) * (lam / mu ^ 2 + kappa * m ^ 2 / (mu - kappa)) := by rfl

/-- The three repaired `O(n⁻²)` coefficients sum to zero, matching the Vieta trace identity. -/
theorem r_coeff2_sum_eq_zero {lam m mu kappa : ℝ} (hmu : mu ≠ 0) (hkap : kappa ≠ 0)
    (hne : mu ≠ kappa) :
    r1Coeff2 lam m mu kappa + r2Coeff2 lam m mu kappa + r3Coeff2 lam m mu kappa = 0 := by
  have hsub : mu - kappa ≠ 0 := sub_ne_zero.mpr hne
  simp only [r1Coeff2_apply, r2Coeff2_apply, r3Coeff2_apply]; field_simp [hmu, hkap, hsub]; ring

private theorem exists_root_ivt_asymp {P : ℕ → ℝ → ℝ} (hcont : ∀ n, Continuous (P n))
    {approx : ℕ → ℝ} {c d : ℝ} (hc : c ≠ 0)
    (hlim : ∀ δ : ℝ, Tendsto (fun n : ℕ ↦ P n (approx n + δ / (n : ℝ) ^ 4)) atTop
      (𝓝 (c * δ + d))) :
    ∃ ρ : ℕ → ℝ,
      (∀ᶠ n in atTop, P n (ρ n) = 0) ∧
      (fun n : ℕ ↦ ρ n - approx n) =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 4) := by
  let M : ℝ := (|d| + 1) / |c|
  have hMpos : 0 < M := div_pos (by positivity) (abs_pos.mpr hc)
  have hmul_abs : c * (if 0 < c then M else -M) = |d| + 1 := by
    split_ifs with h
    · dsimp [M]; rw [abs_of_pos h]; field_simp [ne_of_gt h]
    · have hneg : c < 0 := lt_of_le_of_ne (le_of_not_gt h) hc
      dsimp [M]; rw [abs_of_neg hneg]; field_simp [ne_of_lt hneg]
  have hpos_val : 0 < c * (if 0 < c then M else -M) + d := by linarith [neg_abs_le d]
  have hneg_val : c * (if 0 < c then -M else M) + d < 0 := by
    have : c * (if 0 < c then -M else M) = -(c * (if 0 < c then M else -M)) := by split_ifs <;> ring
    linarith [le_abs_self d]
  have hev_ex : ∀ᶠ n : ℕ in atTop,
      ∃ r ∈ Icc (approx n - M / (n : ℝ) ^ 4) (approx n + M / (n : ℝ) ^ 4), P n r = 0 := by
    filter_upwards [(hlim (if 0 < c then M else -M)).eventually (Ioi_mem_nhds hpos_val),
      (hlim (if 0 < c then -M else M)).eventually (Iio_mem_nhds hneg_val),
      eventually_ge_atTop 1] with n hpos hneg hn
    have hle : approx n - M / (n : ℝ) ^ 4 ≤ approx n + M / (n : ℝ) ^ 4 := by
      linarith [show (0 : ℝ) ≤ M / (n : ℝ) ^ 4 by positivity]
    have hneg_eq : approx n + (-M) / (n : ℝ) ^ 4 = approx n - M / (n : ℝ) ^ 4 := by ring
    split_ifs at hpos hneg with h
    · rw [hneg_eq] at hneg
      exact intermediate_value_Icc hle (hcont n).continuousOn ⟨le_of_lt hneg, le_of_lt hpos⟩
    · rw [hneg_eq] at hpos
      exact intermediate_value_Icc' hle (hcont n).continuousOn ⟨le_of_lt hneg, le_of_lt hpos⟩
  classical
  refine ⟨fun n ↦ if h : ∃ r ∈ Icc (approx n - M / (n : ℝ) ^ 4) (approx n + M / (n : ℝ) ^ 4),
      P n r = 0 then h.choose else approx n,
    hev_ex.mono fun _ h ↦ by dsimp only; split_ifs; exact h.choose_spec.2,
    Asymptotics.isBigO_iff.mpr ⟨M, ?_⟩⟩
  filter_upwards [hev_ex, eventually_ge_atTop 1] with n h hn
  split_ifs
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / (n : ℝ) ^ 4)]
  have habs : |h.choose - approx n| ≤ M / (n : ℝ) ^ 4 :=
    abs_le.mpr ⟨by linarith [h.choose_spec.1.1], by linarith [h.choose_spec.1.2]⟩
  linarith [show M * (1 / (n : ℝ) ^ 4) = M / (n : ℝ) ^ 4 by ring]

private theorem tendsto_inv_nat_pow_zero (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ k) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ k)⁻¹) atTop (𝓝 0) :=
    ((tendsto_pow_atTop (ne_of_gt hk)).comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  simpa [one_div] using h1

private theorem tendsto_even_inv_poly (c0 c2 c4 c6 c8 c10 c12 : ℝ) :
    Tendsto (fun n : ℕ ↦
      c0 + c2 * (1 / (n : ℝ) ^ 2) + c4 * (1 / (n : ℝ) ^ 4) + c6 * (1 / (n : ℝ) ^ 6) +
      c8 * (1 / (n : ℝ) ^ 8) + c10 * (1 / (n : ℝ) ^ 10) + c12 * (1 / (n : ℝ) ^ 12))
      atTop (𝓝 c0) := by
  simpa using ((((((tendsto_const_nhds (x := c0)).add
    ((tendsto_inv_nat_pow_zero 2 (by norm_num)).const_mul c2)).add
    ((tendsto_inv_nat_pow_zero 4 (by norm_num)).const_mul c4)).add
    ((tendsto_inv_nat_pow_zero 6 (by norm_num)).const_mul c6)).add
    ((tendsto_inv_nat_pow_zero 8 (by norm_num)).const_mul c8)).add
    ((tendsto_inv_nat_pow_zero 10 (by norm_num)).const_mul c10)).add
    ((tendsto_inv_nat_pow_zero 12 (by norm_num)).const_mul c12)

private theorem exists_charPoly_root_asymp {lam m mu kappa a0 a1 a2 : ℝ}
    (hc : 3 * a0 ^ 2 + 2 * (kappa + mu) * a0 + kappa * mu ≠ 0)
    (h6 : a0 ^ 3 + (kappa + mu) * a0 ^ 2 + kappa * mu * a0 = 0)
    (h4 : (3 * a0 ^ 2 + 2 * (kappa + mu) * a0 + kappa * mu) * a1 +
      (lam + m ^ 2) * a0 + kappa * lam = 0)
    (h2 : (3 * a0 ^ 2 + 2 * (kappa + mu) * a0 + kappa * mu) * a2 +
      (3 * a0 + kappa + mu) * a1 ^ 2 + (lam + m ^ 2) * a1 = 0) :
    ∃ ρ : ℕ → ℝ,
      (∀ᶠ n in atTop, charPoly1D lam m mu kappa n (ρ n) = 0) ∧
      (fun n : ℕ ↦ ρ n - (a0 * (n : ℝ) ^ 2 + a1 + a2 / (n : ℝ) ^ 2)) =O[atTop]
        (fun n : ℕ ↦ 1 / (n : ℝ) ^ 4) := by
  let c := 3 * a0 ^ 2 + 2 * (kappa + mu) * a0 + kappa * mu
  let s := 3 * a0 + kappa + mu
  let d0 : ℝ := a1 ^ 3 + 2 * s * a1 * a2 + (lam + m ^ 2) * a2
  apply exists_root_ivt_asymp (P := charPoly1D lam m mu kappa)
    (fun n ↦ by unfold charPoly1D; fun_prop) (c := c) (d := d0) hc
  intro δ
  refine (tendsto_even_inv_poly (c * δ + d0)
    (3 * a1 ^ 2 * a2 + s * (a2 ^ 2 + 2 * a1 * δ) + (lam + m ^ 2) * δ)
    (3 * a1 * a2 ^ 2 + 3 * a1 ^ 2 * δ + 2 * s * a2 * δ)
    (a2 ^ 3 + 6 * a1 * a2 * δ + s * δ ^ 2)
    (3 * a2 ^ 2 * δ + 3 * a1 * δ ^ 2) (3 * a2 * δ ^ 2) (δ ^ 3)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [charPoly1D_apply, c, s, d0]
  field_simp [hn']
  linear_combination -(n : ℝ) ^ 18 * h6 - (n : ℝ) ^ 16 * h4 - (n : ℝ) ^ 14 * h2

/-- Rigorous asymptotic existence of the slow eigenvalue `ρ₁(n)` (`asymev1`), valid for all
`λ, μ, κ > 0` (including `κ = μ`): `ρ₁(n) = -λ/μ + r₁² / n² + O(n⁻⁴)`. -/
theorem exists_root1_asymp {lam m mu kappa : ℝ} (hmu : 0 < mu) (hkap : 0 < kappa) :
    ∃ ρ₁ : ℕ → ℝ,
      (∀ᶠ n in atTop, charPoly1D lam m mu kappa n (ρ₁ n) = 0) ∧
      (fun n : ℕ ↦ ρ₁ n - (r1Coeff1 lam mu + r1Coeff2 lam m mu kappa / (n : ℝ) ^ 2)) =O[atTop]
        (fun n : ℕ ↦ 1 / (n : ℝ) ^ 4) := by
  have hmu0 : mu ≠ 0 := ne_of_gt hmu; have hkap0 : kappa ≠ 0 := ne_of_gt hkap
  simpa using exists_charPoly_root_asymp (lam := lam) (m := m) (mu := mu) (kappa := kappa)
    (a0 := 0) (a1 := r1Coeff1 lam mu) (a2 := r1Coeff2 lam m mu kappa)
    (by simpa using mul_ne_zero hkap0 hmu0) (by ring)
    (by simp only [r1Coeff1_apply]; field_simp [hmu0]; ring)
    (by simp only [r1Coeff1_apply, r1Coeff2_apply]; field_simp [hmu0, hkap0]; ring)

/-- Rigorous asymptotic existence of the diffusive eigenvalue `ρ₂(n)` (`asymev2`), under `μ ≠ κ`:
`ρ₂(n) = -κ n² - m²/(μ - κ) + r₂² / n² + O(n⁻⁴)`. -/
theorem exists_root2_asymp {lam m mu kappa : ℝ} (hkap : 0 < kappa) (hne : mu ≠ kappa) :
    ∃ ρ₂ : ℕ → ℝ,
      (∀ᶠ n in atTop, charPoly1D lam m mu kappa n (ρ₂ n) = 0) ∧
      (fun n : ℕ ↦
        ρ₂ n - (-kappa * (n : ℝ) ^ 2 + r2Coeff1 m mu kappa + r2Coeff2 lam m mu kappa / (n : ℝ) ^ 2))
        =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 4) := by
  have hkap0 : kappa ≠ 0 := ne_of_gt hkap; have hsub : mu - kappa ≠ 0 := sub_ne_zero.mpr hne
  exact exists_charPoly_root_asymp (lam := lam) (m := m) (mu := mu) (kappa := kappa)
    (a0 := -kappa) (a1 := r2Coeff1 m mu kappa) (a2 := r2Coeff2 lam m mu kappa)
    (by convert mul_ne_zero hkap0 (sub_ne_zero.mpr hne.symm) using 1; ring) (by ring)
    (by simp only [r2Coeff1_apply]; field_simp [hsub]; ring)
    (by simp only [r2Coeff1_apply, r2Coeff2_apply]; field_simp [hkap0, hsub]; ring)

/-- Rigorous asymptotic existence of the viscous eigenvalue `ρ₃(n)` with the repaired `O(n⁻²)`
coefficient `r₃² = (λ/μ + m²/(μ-κ))(λ/μ² + m²/(μ-κ)²)` (`asymev3`, Erratum 1 repair). -/
theorem exists_root3_asymp {lam m mu kappa : ℝ} (hmu : 0 < mu) (hne : mu ≠ kappa) :
    ∃ ρ₃ : ℕ → ℝ,
      (∀ᶠ n in atTop, charPoly1D lam m mu kappa n (ρ₃ n) = 0) ∧
      (fun n : ℕ ↦
        ρ₃ n - (-mu * (n : ℝ) ^ 2 + r3Coeff1 lam m mu kappa +
          r3Coeff2 lam m mu kappa / (n : ℝ) ^ 2))
        =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 4) := by
  have hmu0 : mu ≠ 0 := ne_of_gt hmu; have hsub : mu - kappa ≠ 0 := sub_ne_zero.mpr hne
  exact exists_charPoly_root_asymp (lam := lam) (m := m) (mu := mu) (kappa := kappa)
    (a0 := -mu) (a1 := r3Coeff1 lam m mu kappa) (a2 := r3Coeff2 lam m mu kappa)
    (by convert mul_ne_zero hmu0 hsub using 1; ring) (by ring)
    (by simp only [r3Coeff1_apply]; field_simp [hmu0, hsub]; ring)
    (by simp only [r3Coeff1_apply, r3Coeff2_apply]; field_simp [hmu0, hsub]; ring)

/-- Any root sequence `ρ₃(n)` of `charPoly1D` with `ρ₃(n) + μ n² → r₃¹` necessarily satisfies
`n² (ρ₃(n) + μ n² - r₃¹) → r₃²` (uniqueness of the repaired `O(n⁻²)` coefficient). -/
theorem root3_second_coeff_tendsto {lam m mu kappa : ℝ} (hmu : 0 < mu) (hne : mu ≠ kappa)
    {ρ₃ : ℕ → ℝ} (hroot : ∀ᶠ n in atTop, charPoly1D lam m mu kappa n (ρ₃ n) = 0)
    (hlim1 : Tendsto (fun n : ℕ ↦ ρ₃ n + mu * (n : ℝ) ^ 2) atTop (𝓝 (r3Coeff1 lam m mu kappa))) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (ρ₃ n + mu * (n : ℝ) ^ 2 - r3Coeff1 lam m mu kappa))
      atTop (𝓝 (r3Coeff2 lam m mu kappa)) := by
  have hmu0 : mu ≠ 0 := ne_of_gt hmu
  have hsub : mu - kappa ≠ 0 := sub_ne_zero.mpr hne
  let a1 := r3Coeff1 lam m mu kappa
  let ε : ℕ → ℝ := fun n ↦ ρ₃ n + mu * (n : ℝ) ^ 2 - a1
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    simpa [ε, a1, sub_self] using hlim1.sub (tendsto_const_nhds (x := a1))
  let denom : ℕ → ℝ := fun n ↦
    mu * (mu - kappa) + (1 / (n : ℝ) ^ 2) *
      ((kappa - 2 * mu) * (2 * a1 + ε n) + (lam + m ^ 2)) +
      (1 / (n : ℝ) ^ 4) * (3 * a1 ^ 2 + 3 * a1 * ε n + (ε n) ^ 2)
  have hdenom : Tendsto denom atTop (𝓝 (mu * (mu - kappa))) := by
    have ht1 : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ) ^ 2) *
        ((kappa - 2 * mu) * (2 * a1 + ε n) + (lam + m ^ 2))) atTop (𝓝 0) := by
      simpa using (tendsto_inv_nat_pow_zero 2 (by norm_num)).mul
        ((((tendsto_const_nhds (x := 2 * a1)).add hε0).const_mul (kappa - 2 * mu)).add
          (tendsto_const_nhds (x := lam + m ^ 2)))
    have ht2 : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ) ^ 4) *
        (3 * a1 ^ 2 + 3 * a1 * ε n + (ε n) ^ 2)) atTop (𝓝 0) := by
      simpa using (tendsto_inv_nat_pow_zero 4 (by norm_num)).mul
        (((tendsto_const_nhds (x := 3 * a1 ^ 2)).add (hε0.const_mul (3 * a1))).add (hε0.pow 2))
    simpa [denom] using ((tendsto_const_nhds (x := mu * (mu - kappa))).add ht1).add ht2
  let num : ℕ → ℝ := fun n ↦
    -((kappa - 2 * mu) * a1 ^ 2 + (lam + m ^ 2) * a1) - a1 ^ 3 * (1 / (n : ℝ) ^ 2)
  have hnum : Tendsto num atTop (𝓝 (-((kappa - 2 * mu) * a1 ^ 2 + (lam + m ^ 2) * a1))) := by
    have hsub2 := (tendsto_const_nhds (x := -((kappa - 2 * mu) * a1 ^ 2 + (lam + m ^ 2) * a1))).sub
      ((tendsto_inv_nat_pow_zero 2 (by norm_num)).const_mul (a1 ^ 3))
    simpa [num] using hsub2
  have hfrac : -((kappa - 2 * mu) * a1 ^ 2 + (lam + m ^ 2) * a1) / (mu * (mu - kappa)) =
      r3Coeff2 lam m mu kappa := by
    simp only [a1, r3Coeff1_apply, r3Coeff2_apply]; field_simp [hmu0, hsub]; ring
  have hquot : Tendsto (fun n ↦ num n / denom n) atTop (𝓝 (r3Coeff2 lam m mu kappa)) := by
    rw [← hfrac]; exact hnum.div hdenom (mul_ne_zero hmu0 hsub)
  refine hquot.congr' ?_
  filter_upwards [hroot, hdenom.eventually_ne (mul_ne_zero hmu0 hsub),
    eventually_ge_atTop 1] with n hr hd hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show ρ₃ n = -mu * (n : ℝ) ^ 2 + a1 + ε n by simp [ε], charPoly1D_apply] at hr
  have hmul : (n : ℝ) ^ 2 * ε n * denom n = num n := by
    have hkill : (n : ℝ) ^ 4 * (mu * (mu - kappa) * a1 - (lam + m ^ 2) * mu + kappa * lam) = 0 := by
      simp only [a1, r3Coeff1_apply]; field_simp [hmu0, hsub]; ring
    have hexp :
        (-mu * (n : ℝ) ^ 2 + a1 + ε n) ^ 3 +
        (kappa + mu) * (n : ℝ) ^ 2 * (-mu * (n : ℝ) ^ 2 + a1 + ε n) ^ 2 +
        (kappa * mu * (n : ℝ) ^ 4 + (lam + m ^ 2) * (n : ℝ) ^ 2) *
          (-mu * (n : ℝ) ^ 2 + a1 + ε n) + kappa * lam * (n : ℝ) ^ 4 =
        (n : ℝ) ^ 4 * (mu * (mu - kappa) * a1 - (lam + m ^ 2) * mu + kappa * lam) +
        (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 * ε n * denom n - num n) := by
      simp only [denom, num]; field_simp [hn']; ring
    rw [hexp, hkill, zero_add] at hr
    linarith [mul_eq_zero.mp hr |>.resolve_left (pow_ne_zero 2 hn')]
  exact (eq_div_iff hd).mpr hmul |>.symm

/-- Erratum 1 counterexample (`asymev3`): for `λ = 1, μ = 3, κ = 1, m = 1` (all `> 0`, `μ ≠ κ`),
the paper's printed `O(n⁻²)` coefficient equals `55 / 108`, whereas the true coefficient equals
`65 / 216`, and no root sequence `ρ₃(n)` with `ρ₃(n) + 3 n² → 5/6` has `O(n⁻²)` coefficient
`55 / 108`. -/
theorem erratum_asymev3_counterexample :
    r3Coeff2 1 1 3 1 = 65 / 216 ∧
    r3Coeff2Paper 1 1 3 1 = 55 / 108 ∧
    r3Coeff2 1 1 3 1 ≠ r3Coeff2Paper 1 1 3 1 ∧
    ∀ ρ₃ : ℕ → ℝ,
      (∀ᶠ n in atTop, charPoly1D 1 1 3 1 n (ρ₃ n) = 0) →
      Tendsto (fun n : ℕ ↦ ρ₃ n + 3 * (n : ℝ) ^ 2) atTop (𝓝 (r3Coeff1 1 1 3 1)) →
      ¬ Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (ρ₃ n + 3 * (n : ℝ) ^ 2 - r3Coeff1 1 1 3 1))
          atTop (𝓝 (r3Coeff2Paper 1 1 3 1)) := by
  have htrue : r3Coeff2 1 1 3 1 = 65 / 216 := by simp only [r3Coeff2_apply]; norm_num
  have hpaper : r3Coeff2Paper 1 1 3 1 = 55 / 108 := by simp only [r3Coeff2Paper_apply]; norm_num
  have hne : r3Coeff2 1 1 3 1 ≠ r3Coeff2Paper 1 1 3 1 := by rw [htrue, hpaper]; norm_num
  refine ⟨htrue, hpaper, hne, fun ρ₃ hroot hlim1 hlim_paper ↦ ?_⟩
  exact hne (tendsto_nhds_unique
    (root3_second_coeff_tendsto (lam := 1) (m := 1) (mu := 3) (kappa := 1)
      (by norm_num) (by norm_num) hroot hlim1) hlim_paper)

/-! ### 4. Eigenvector `ξ₁(n)` and Exact Oscillating Solutions (`oscsol1`, `oscsol2`) -/

/-- Leading `O(n²)` matrix `A₀` in the decomposition `A(n) = n² A₀ + A₁`. -/
def matA0 (lam m mu kappa : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 0; -lam, -mu, m; 0, 0, -kappa]

/-- Definitional unfolding lemma for `matA0`. -/
theorem matA0_def (lam m mu kappa : ℝ) :
    matA0 lam m mu kappa = !![0, 0, 0; -lam, -mu, m; 0, 0, -kappa] := by rfl

/-- `O(1)` matrix `A₁` in the decomposition `A(n) = n² A₀ + A₁`. -/
def matA1 (m : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 0; 0, -m, 0]

/-- Definitional unfolding lemma for `matA1`. -/
theorem matA1_def (m : ℝ) : matA1 m = !![0, 1, 0; 0, 0, 0; 0, -m, 0] := by rfl

/-- Exact matrix decomposition `A(n) = n² A₀ + A₁`. -/
theorem systemMatrix1D_decomp (lam m mu kappa : ℝ) (n : ℕ) :
    systemMatrix1D lam m mu kappa n = (n : ℝ) ^ 2 • matA0 lam m mu kappa + matA1 m := by
  rw [systemMatrix1D_def, matA0_def, matA1_def]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Leading eigenvector term `ξ₁⁰ = (μ, -λ, 0)ᵀ`. -/
def xi1Zero (lam mu : ℝ) : Fin 3 → ℝ := ![mu, -lam, 0]

/-- Definitional unfolding lemma for `xi1Zero`. -/
theorem xi1Zero_def (lam mu : ℝ) : xi1Zero lam mu = ![mu, -lam, 0] := by rfl

/-- First-order eigenvector correction `ξ₁¹ = (-λ/μ, m²λ/(κμ), mλ/κ)ᵀ`. -/
noncomputable def xi1One (lam m mu kappa : ℝ) : Fin 3 → ℝ :=
  ![-lam / mu, m ^ 2 * lam / (kappa * mu), m * lam / kappa]

/-- Definitional unfolding lemma for `xi1One`. -/
theorem xi1One_def (lam m mu kappa : ℝ) :
    xi1One lam m mu kappa = ![-lam / mu, m ^ 2 * lam / (kappa * mu), m * lam / kappa] := by rfl

/-- Formal perturbation equations for `(ξ₁⁰, ξ₁¹)`: `A₀ ξ₁⁰ = 0`,
`A₀ ξ₁¹ = -(A₁ - r₁¹ I) ξ₁⁰`, and solvability of `A₀ ξ₁² = -(A₁ - r₁¹ I) ξ₁¹ + r₁² ξ₁⁰`. -/
theorem formal_eigenvector_expansion {lam m mu kappa : ℝ} (hmu : mu ≠ 0) (hkap : kappa ≠ 0) :
    matA0 lam m mu kappa *ᵥ xi1Zero lam mu = 0 ∧
    matA0 lam m mu kappa *ᵥ xi1One lam m mu kappa =
      -((matA1 m - Matrix.scalar (Fin 3) (r1Coeff1 lam mu)) *ᵥ xi1Zero lam mu) ∧
    ∃ xi1Two : Fin 3 → ℝ,
      matA0 lam m mu kappa *ᵥ xi1Two =
        -((matA1 m - Matrix.scalar (Fin 3) (r1Coeff1 lam mu)) *ᵥ xi1One lam m mu kappa) +
        r1Coeff2 lam m mu kappa • xi1Zero lam mu := by
  refine ⟨?_, ?_, ?_⟩
  · ext i; fin_cases i <;>
      simp [matA0_def, xi1Zero_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · ext i; fin_cases i
    · suffices (0 : ℝ) = lam + r1Coeff1 lam mu * mu by
        simpa [matA0_def, matA1_def, xi1Zero_def, xi1One_def, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three, Matrix.scalar_apply] using this
      simp only [r1Coeff1_apply]; field_simp [hmu]; ring
    · suffices -lam * (-lam / mu) + -mu * (m ^ 2 * lam / (kappa * mu)) + m * (m * lam / kappa) =
          -(r1Coeff1 lam mu * lam) by
        simpa [matA0_def, matA1_def, xi1Zero_def, xi1One_def, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three, Matrix.scalar_apply] using this
      simp only [r1Coeff1_apply]; field_simp [hmu, hkap]; ring
    · suffices -kappa * (m * lam / kappa) = -(m * lam) by
        simpa [matA0_def, matA1_def, xi1Zero_def, xi1One_def, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three, Matrix.scalar_apply] using this
      field_simp [hkap]
  · let rhs := -((matA1 m - Matrix.scalar (Fin 3) (r1Coeff1 lam mu)) *ᵥ xi1One lam m mu kappa) +
      r1Coeff2 lam m mu kappa • xi1Zero lam mu
    refine ⟨![0, (m * (-rhs 2 / kappa) - rhs 1) / mu, -rhs 2 / kappa], ?_⟩
    ext i; fin_cases i
    · simp [matA0_def, rhs, matA1_def, xi1Zero_def, xi1One_def, r1Coeff1_apply, r1Coeff2_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.scalar_apply]
      field_simp [hmu, hkap]; ring
    · change (matA0 lam m mu kappa *ᵥ ![0, (m * (-rhs 2 / kappa) - rhs 1) / mu,
        -rhs 2 / kappa]) 1 = rhs 1
      simp only [matA0_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.vecHead]
      field_simp [hmu, hkap]; ring
    · change (matA0 lam m mu kappa *ᵥ ![0, (m * (-rhs 2 / kappa) - rhs 1) / mu,
        -rhs 2 / kappa]) 2 = rhs 2
      simp only [matA0_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.vecHead]
      field_simp [hkap]; ring

/-- Exact eigenvector `ξ₁(n)` associated to a root `ρ` of `charPoly1D` with `ρ + κ n² ≠ 0`. -/
noncomputable def eigenvector1D (lam m mu kappa : ℝ) (n : ℕ) (ρ : ℝ) : Fin 3 → ℝ :=
  ![mu - lam / (mu * (n : ℝ) ^ 2), ρ * (mu - lam / (mu * (n : ℝ) ^ 2)),
    -m * ρ * (mu - lam / (mu * (n : ℝ) ^ 2)) / (ρ + kappa * (n : ℝ) ^ 2)]

/-- Definitional unfolding lemma for `eigenvector1D`. -/
theorem eigenvector1D_def (lam m mu kappa : ℝ) (n : ℕ) (ρ : ℝ) :
    eigenvector1D lam m mu kappa n ρ =
      ![mu - lam / (mu * (n : ℝ) ^ 2), ρ * (mu - lam / (mu * (n : ℝ) ^ 2)),
        -m * ρ * (mu - lam / (mu * (n : ℝ) ^ 2)) / (ρ + kappa * (n : ℝ) ^ 2)] := by rfl

/-- Exact eigenvector identity `A(n) ξ₁(n) = ρ ξ₁(n)` whenever `charPoly1D lam m mu kappa n ρ = 0`
and `ρ + κ n² ≠ 0`. -/
theorem systemMatrix1D_mulVec_eigenvector1D {lam m mu kappa ρ : ℝ} {n : ℕ}
    (hroot : charPoly1D lam m mu kappa n ρ = 0) (hden : ρ + kappa * (n : ℝ) ^ 2 ≠ 0) :
    systemMatrix1D lam m mu kappa n *ᵥ eigenvector1D lam m mu kappa n ρ =
      ρ • eigenvector1D lam m mu kappa n ρ := by
  let ca : ℝ := mu - lam / (mu * (n : ℝ) ^ 2)
  have hvec : eigenvector1D lam m mu kappa n ρ =
      ![ca, ρ * ca, -m * ρ * ca / (ρ + kappa * (n : ℝ) ^ 2)] := rfl
  ext i; fin_cases i
  · simp [systemMatrix1D_def, hvec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · change (systemMatrix1D lam m mu kappa n *ᵥ eigenvector1D lam m mu kappa n ρ) 1 =
      ρ * eigenvector1D lam m mu kappa n ρ 1
    simp only [systemMatrix1D_def, hvec, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val', Matrix.cons_val_fin_one]
    rw [charPoly1D_apply] at hroot
    have hmul : (ρ + kappa * (n : ℝ) ^ 2) *
        (-lam * (n : ℝ) ^ 2 * ca + -mu * (n : ℝ) ^ 2 * (ρ * ca) +
          m * (n : ℝ) ^ 2 * (-m * ρ * ca / (ρ + kappa * (n : ℝ) ^ 2)) - ρ * (ρ * ca)) =
        -ca * (ρ ^ 3 + (kappa + mu) * (n : ℝ) ^ 2 * ρ ^ 2 +
          (kappa * mu * (n : ℝ) ^ 4 + (lam + m ^ 2) * (n : ℝ) ^ 2) * ρ +
          kappa * lam * (n : ℝ) ^ 4) := by field_simp [hden]; ring
    rw [hroot, mul_zero] at hmul
    linarith [mul_eq_zero.mp hmul |>.resolve_left hden]
  · change (systemMatrix1D lam m mu kappa n *ᵥ eigenvector1D lam m mu kappa n ρ) 2 =
      ρ * eigenvector1D lam m mu kappa n ρ 2
    simp only [systemMatrix1D_def, hvec, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.vecHead]
    apply mul_left_cancel₀ hden; field_simp [hden]; ring

private theorem isBigO_inv_four_le_two :
    (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 4) =O[atTop] (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hpos4 : (0 : ℝ) < (n : ℝ) ^ 4 := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hpos4),
    abs_of_pos (one_div_pos.mpr hpos2), one_mul, one_div_le_one_div hpos4 hpos2]
  nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (n : ℝ) ^ 2 by nlinarith) (le_of_lt hpos2)]

private theorem isBigO_two_of_four {f : ℕ → ℝ} {a b : ℝ}
    (h : (fun n : ℕ ↦ f n - (a + b / (n : ℝ) ^ 2)) =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 4)) :
    (fun n : ℕ ↦ f n - a) =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
  ((h.trans isBigO_inv_four_le_two).add ((isBigO_refl _ _).const_mul_left b)).congr'
    (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl

/-- Componentwise `O(n⁻⁴)` asymptotic expansion `ξ₁(n) = ξ₁⁰ + n⁻² ξ₁¹ + O(n⁻⁴)`. -/
theorem eigenvector1D_asymp {lam m mu kappa : ℝ} (hmu : 0 < mu) (hkap : 0 < kappa)
    {ρ₁ : ℕ → ℝ}
    (hasymp : (fun n : ℕ ↦ ρ₁ n - (r1Coeff1 lam mu + r1Coeff2 lam m mu kappa / (n : ℝ) ^ 2))
      =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 4)) :
    ∀ j : Fin 3,
      (fun n : ℕ ↦ eigenvector1D lam m mu kappa n (ρ₁ n) j -
        (xi1Zero lam mu j + xi1One lam m mu kappa j / (n : ℝ) ^ 2))
      =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 4) := by
  have hmu0 : mu ≠ 0 := ne_of_gt hmu; have hkap0 : kappa ≠ 0 := ne_of_gt hkap
  let a1 := r1Coeff1 lam mu; let a2 := r1Coeff2 lam m mu kappa
  let r : ℕ → ℝ := fun n ↦ ρ₁ n - (a1 + a2 / (n : ℝ) ^ 2)
  have hρ_lim : Tendsto ρ₁ atTop (𝓝 a1) := by
    have h1 := (hasymp.trans_tendsto (tendsto_inv_nat_pow_zero 4 (by norm_num))).add
      ((tendsto_const_nhds (x := a1)).add ((tendsto_inv_nat_pow_zero 2 (by norm_num)).const_mul a2))
    rw [mul_zero, add_zero, zero_add] at h1
    exact h1.congr fun n ↦ by dsimp only [a1, a2]; ring
  intro j; fin_cases j
  · refine (isBigO_zero (fun n : ℕ ↦ 1 / (n : ℝ) ^ 4) atTop).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [eigenvector1D_def, xi1Zero_def, xi1One_def]; field_simp [hmu0, hn']; ring
  · have hstep : ∀ᶠ n : ℕ in atTop,
        eigenvector1D lam m mu kappa n (ρ₁ n) 1 -
          (xi1Zero lam mu 1 + xi1One lam m mu kappa 1 / (n : ℝ) ^ 2) =
        r n * (mu - lam / (mu * (n : ℝ) ^ 2)) - (a2 * lam / mu) * (1 / (n : ℝ) ^ 4) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [eigenvector1D_def, xi1Zero_def, xi1One_def, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      rw [show ρ₁ n = a1 + a2 / (n : ℝ) ^ 2 + r n by simp [r]]
      simp only [a1, a2, r1Coeff1_apply, r1Coeff2_apply]; field_simp [hmu0, hkap0, hn']; ring
    have hbd : (fun n : ℕ ↦ mu - lam / (mu * (n : ℝ) ^ 2)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
      have hlim' : Tendsto (fun n : ℕ ↦ mu - lam / mu * (1 / (n : ℝ) ^ 2)) atTop (𝓝 mu) := by
        simpa using (tendsto_const_nhds (x := mu)).sub
          ((tendsto_inv_nat_pow_zero 2 (by norm_num)).const_mul (lam / mu))
      refine (hlim'.congr' ?_).isBigO_one ℝ
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hmu0, hn']
    exact (((hasymp.mul hbd).congr' EventuallyEq.rfl (Eventually.of_forall fun _ ↦ mul_one _)).sub
      ((isBigO_refl _ _).const_mul_left (a2 * lam / mu))).congr'
      (hstep.mono fun _ h ↦ h.symm) EventuallyEq.rfl
  · have hden_lim : Tendsto (fun n : ℕ ↦ (ρ₁ n + kappa * (n : ℝ) ^ 2) / (n : ℝ) ^ 2)
        atTop (𝓝 kappa) := by
      have hlim' : Tendsto (fun n : ℕ ↦ ρ₁ n * (1 / (n : ℝ) ^ 2) + kappa) atTop (𝓝 kappa) := by
        simpa using (hρ_lim.mul (tendsto_inv_nat_pow_zero 2 (by norm_num))).add
          (tendsto_const_nhds (x := kappa))
      refine hlim'.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hn']
    have hinv_bd : (fun n : ℕ ↦ (n : ℝ) ^ 2 / (ρ₁ n + kappa * (n : ℝ) ^ 2)) =O[atTop]
        (fun _ : ℕ ↦ (1 : ℝ)) :=
      ((hden_lim.inv₀ hkap0).congr fun n ↦ inv_div _ _).isBigO_one ℝ
    have ht1 : (fun n : ℕ ↦ (ρ₁ n - a1) * (1 / (n : ℝ) ^ 2)) =O[atTop]
        (fun n : ℕ ↦ 1 / (n : ℝ) ^ 4) :=
      ((isBigO_two_of_four hasymp).mul (isBigO_refl (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) atTop)).congr'
        EventuallyEq.rfl (Eventually.of_forall fun _ ↦ by ring)
    have ht2 : (fun n : ℕ ↦ ρ₁ n * (1 / (n : ℝ) ^ 4)) =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 4) :=
      ((hρ_lim.isBigO_one ℝ).mul (isBigO_refl _ _)).congr' EventuallyEq.rfl
        (Eventually.of_forall fun _ ↦ one_mul _)
    have hnumO4 : (fun n : ℕ ↦
        (-m * ρ₁ n * (mu - lam / (mu * (n : ℝ) ^ 2)) -
          (m * lam / kappa) * (ρ₁ n + kappa * (n : ℝ) ^ 2) / (n : ℝ) ^ 2) / (n : ℝ) ^ 2) =O[atTop]
        (fun n : ℕ ↦ 1 / (n : ℝ) ^ 4) := by
      refine ((ht1.const_mul_left (-m * mu)).add
        (ht2.const_mul_left (m * lam / mu - m * lam / kappa))).congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [a1, r1Coeff1_apply]; field_simp [hmu0, hkap0, hn']; ring
    refine (hinv_bd.mul hnumO4).congr' ?_ (Eventually.of_forall fun _ ↦ one_mul _)
    filter_upwards [hden_lim.eventually_ne hkap0, eventually_ge_atTop 1] with n hd hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hden' : ρ₁ n + kappa * (n : ℝ) ^ 2 ≠ 0 := fun h0 ↦ hd (by rw [h0, zero_div])
    change (n : ℝ) ^ 2 / (ρ₁ n + kappa * (n : ℝ) ^ 2) *
        ((-m * ρ₁ n * (mu - lam / (mu * (n : ℝ) ^ 2)) -
          (m * lam / kappa) * (ρ₁ n + kappa * (n : ℝ) ^ 2) / (n : ℝ) ^ 2) / (n : ℝ) ^ 2) =
        (-m * ρ₁ n * (mu - lam / (mu * (n : ℝ) ^ 2)) / (ρ₁ n + kappa * (n : ℝ) ^ 2)) -
        (0 + (m * lam / kappa) / (n : ℝ) ^ 2)
    apply mul_left_cancel₀ hden'; field_simp [hmu0, hkap0, hn', hden']; ring

/-- Exact oscillating displacement solution `u_n(t, x)` associated to `(ρ, ξ₁(n))` (`oscsol1`). -/
noncomputable def oscSol1DU (lam mu : ℝ) (n : ℕ) (ρ : ℝ) (t x : ℝ) : ℂ :=
  ansatzU n (fun τ ↦ (((mu - lam / (mu * (n : ℝ) ^ 2) : ℝ) : ℂ)) * Complex.exp ((ρ : ℂ) * τ)) t x

/-- Definitional evaluation lemma for `oscSol1DU`. -/
@[simp] theorem oscSol1DU_apply (lam mu : ℝ) (n : ℕ) (ρ : ℝ) (t x : ℝ) :
    oscSol1DU lam mu n ρ t x =
      ansatzU n (fun τ ↦ (((mu - lam / (mu * (n : ℝ) ^ 2) : ℝ) : ℂ)) * Complex.exp ((ρ : ℂ) * τ))
        t x := by rfl

/-- Exact oscillating temperature solution `θ_n(t, x)` associated to `(ρ, ξ₁(n))` (`oscsol1`). -/
noncomputable def oscSol1DTheta (lam m mu kappa : ℝ) (n : ℕ) (ρ : ℝ) (t x : ℝ) : ℂ :=
  ansatzTheta n
    (fun τ ↦ (((-m * ρ * (mu - lam / (mu * (n : ℝ) ^ 2)) / (ρ + kappa * (n : ℝ) ^ 2) : ℝ) : ℂ)) *
      Complex.exp ((ρ : ℂ) * τ)) t x

/-- Definitional evaluation lemma for `oscSol1DTheta`. -/
@[simp] theorem oscSol1DTheta_apply (lam m mu kappa : ℝ) (n : ℕ) (ρ : ℝ) (t x : ℝ) :
    oscSol1DTheta lam m mu kappa n ρ t x =
      ansatzTheta n
        (fun τ ↦ (((-m * ρ * (mu - lam / (mu * (n : ℝ) ^ 2)) /
          (ρ + kappa * (n : ℝ) ^ 2) : ℝ) : ℂ)) * Complex.exp ((ρ : ℂ) * τ)) t x := by rfl

private theorem hasDerivAt_const_mul_cexp (c ρ : ℂ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ c * Complex.exp (ρ * (τ : ℂ)))
      (c * ρ * Complex.exp (ρ * (t : ℂ))) t := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ ρ * (τ : ℂ)) ρ t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul ρ
  convert h1.cexp.const_mul c using 1; ring

/-- For any `n ≠ 0` and root `ρ` of `charPoly1D` with `ρ + κ n² ≠ 0`, `(oscSol1DU, oscSol1DTheta)`
is an exact solution of (`lintve1`). -/
theorem oscSol1D_solves {lam m mu kappa ρ : ℝ} {n : ℕ} (hn : n ≠ 0)
    (hroot : charPoly1D lam m mu kappa n ρ = 0) (hden : ρ + kappa * (n : ℝ) ^ 2 ≠ 0) :
    IsLinearThermoVisco1DSol lam m mu kappa (oscSol1DU lam mu n ρ)
      (oscSol1DTheta lam m mu kappa n ρ) := by
  let ca : ℝ := mu - lam / (mu * (n : ℝ) ^ 2)
  let cb : ℝ := -m * ρ * ca / (ρ + kappa * (n : ℝ) ^ 2)
  let a : ℝ → ℂ := fun τ ↦ (ca : ℂ) * Complex.exp ((ρ : ℂ) * (τ : ℂ))
  let b : ℝ → ℂ := fun τ ↦ (cb : ℂ) * Complex.exp ((ρ : ℂ) * (τ : ℂ))
  have ha_d := fun t : ℝ ↦ hasDerivAt_const_mul_cexp (ca : ℂ) (ρ : ℂ) t
  have hb_d := fun t : ℝ ↦ hasDerivAt_const_mul_cexp (cb : ℂ) (ρ : ℂ) t
  have ha' : deriv a = fun τ : ℝ ↦ ((ca : ℂ) * (ρ : ℂ)) * Complex.exp ((ρ : ℂ) * (τ : ℂ)) :=
    funext fun t ↦ (ha_d t).deriv
  have ha''_d : ∀ t : ℝ, HasDerivAt (deriv a)
      (((ca : ℂ) * (ρ : ℂ)) * (ρ : ℂ) * Complex.exp ((ρ : ℂ) * (t : ℂ))) t := by
    rw [ha']; exact fun t ↦ hasDerivAt_const_mul_cexp _ _ t
  rw [show oscSol1DU lam mu n ρ = ansatzU n a from rfl,
    show oscSol1DTheta lam m mu kappa n ρ = ansatzTheta n b from rfl,
    ansatz_solves_lintve1_iff_ode1 hn (fun t ↦ (ha_d t).differentiableAt)
      (fun t ↦ (ha''_d t).differentiableAt) (fun t ↦ (hb_d t).differentiableAt)]
  have heig := systemMatrix1D_mulVec_eigenvector1D hroot hden
  have hrow1 := congr_fun heig 1; have hrow2 := congr_fun heig 2
  simp only [systemMatrix1D_def, eigenvector1D_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.vecHead, Pi.smul_apply,
    smul_eq_mul, zero_mul, zero_add] at hrow1 hrow2
  have hrow1C : -(lam : ℂ) * (n : ℂ) ^ 2 * (ca : ℂ) -
      (mu : ℂ) * (n : ℂ) ^ 2 * ((ρ : ℂ) * (ca : ℂ)) +
      (m : ℂ) * (n : ℂ) ^ 2 * (cb : ℂ) = (ρ : ℂ) * ((ρ : ℂ) * (ca : ℂ)) := by
    exact_mod_cast (by dsimp only [ca, cb]; linear_combination hrow1 :
      -lam * (n : ℝ) ^ 2 * ca - mu * (n : ℝ) ^ 2 * (ρ * ca) + m * (n : ℝ) ^ 2 * cb = ρ * (ρ * ca))
  have hrow2C : -(m : ℂ) * ((ρ : ℂ) * (ca : ℂ)) - (kappa : ℂ) * (n : ℂ) ^ 2 * (cb : ℂ) =
      (ρ : ℂ) * (cb : ℂ) := by
    exact_mod_cast (by dsimp only [ca, cb]; linear_combination hrow2 :
      -m * (ρ * ca) - kappa * (n : ℝ) ^ 2 * cb = ρ * cb)
  intro t; rw [(ha''_d t).deriv, (ha_d t).deriv, (hb_d t).deriv]
  exact ⟨by dsimp only [a, b]; linear_combination -Complex.exp ((ρ : ℂ) * (t : ℂ)) * hrow1C,
    by dsimp only [a, b]; linear_combination -Complex.exp ((ρ : ℂ) * (t : ℂ)) * hrow2C⟩

private theorem cexp_real_sub_one_isBigO {f g : ℕ → ℝ}
    (hf : f =O[atTop] g) (hg0 : Tendsto g atTop (𝓝 0)) :
    (fun n : ℕ ↦ Complex.exp ((f n : ℂ)) - 1) =O[atTop] g := by
  have hd : HasDerivAt (fun y : ℝ ↦ Complex.exp (y : ℂ)) 1 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).cexp
  exact ((by simpa using hd.isBigO_sub :
    (fun y : ℝ ↦ Complex.exp (y : ℂ) - 1) =O[𝓝 (0 : ℝ)] (fun y : ℝ ↦ y)).comp_tendsto
      (hf.trans_tendsto hg0)).trans hf

private theorem osc_mode_asymp {ρ c : ℕ → ℝ} {ρ0 c0 : ℝ}
    (hρ : (fun n : ℕ ↦ ρ n - ρ0) =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2))
    (hc : (fun n : ℕ ↦ c n - c0) =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2)) (t x : ℝ) :
    (fun n : ℕ ↦ Complex.I * (c n : ℂ) * Complex.exp ((ρ n : ℂ) * (t : ℂ)) *
        Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) -
      Complex.I * (c0 : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ) + (ρ0 : ℂ) * (t : ℂ)))
      =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) := by
  have h2 := tendsto_inv_nat_pow_zero 2 (by norm_num)
  have hexp_diff : (fun n : ℕ ↦ Complex.exp (((ρ n - ρ0) * t : ℝ) : ℂ) - 1) =O[atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
    cexp_real_sub_one_isBigO (by simpa [mul_comm] using hρ.const_mul_left t) h2
  have hexp_bd : (fun n : ℕ ↦ Complex.exp (((ρ n - ρ0) * t : ℝ) : ℂ)) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
    have hlim' : Tendsto (fun n : ℕ ↦ Complex.exp (((ρ n - ρ0) * t : ℝ) : ℂ)) atTop (𝓝 1) := by
      simpa using (hexp_diff.trans_tendsto h2).add (tendsto_const_nhds (x := (1 : ℂ)))
    exact hlim'.isBigO_one ℝ
  have hE_bd : (fun n : ℕ ↦
      Complex.exp (Complex.I * (n : ℂ) * (x : ℂ) + (ρ0 : ℂ) * (t : ℂ))) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) :=
    Asymptotics.isBigO_iff.mpr ⟨Real.exp (ρ0 * t), Eventually.of_forall fun _ ↦ by
      rw [Complex.norm_exp]; simp [Complex.add_re, Complex.mul_re]⟩
  have hcC : (fun n : ℕ ↦ ((c n - c0 : ℝ) : ℂ)) =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) := by
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hc
    exact Asymptotics.isBigO_iff.mpr ⟨C, hC.mono fun _ hn ↦ by rw [Complex.norm_real]; exact hn⟩
  have hterm1 := (hcC.mul hexp_bd).congr' EventuallyEq.rfl (Eventually.of_forall fun _ ↦ mul_one _)
  have hsum := ((hterm1.add (hexp_diff.const_mul_left (c0 : ℂ))).const_mul_left Complex.I).mul hE_bd
  refine hsum.congr' (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun _ ↦ mul_one _)
  have hsplit : Complex.exp ((ρ n : ℂ) * (t : ℂ)) * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) =
      Complex.exp (((ρ n - ρ0) * t : ℝ) : ℂ) *
        Complex.exp (Complex.I * (n : ℂ) * (x : ℂ) + (ρ0 : ℂ) * (t : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
    simp only [Complex.ofReal_mul, Complex.ofReal_sub]; ring
  dsimp only; rw [Complex.ofReal_sub, mul_assoc (Complex.I * (c n : ℂ)), hsplit]; ring

private theorem tendsto_zero_of_inv_mul_bd {f g : ℕ → ℂ}
    (hrel : ∀ᶠ n : ℕ in atTop, f n = (-Complex.I) * ((n : ℂ)⁻¹ * g n))
    (hg_bd : g =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) : Tendsto f atTop (𝓝 0) :=
  ((((Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun _ ↦ by simp [one_div]⟩ :
      (fun n : ℕ ↦ ((n : ℂ)⁻¹)) =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 1)).mul hg_bd).const_mul_left
      (-Complex.I)).congr' (hrel.mono fun _ h ↦ h.symm)
    (Eventually.of_forall fun _ ↦ mul_one _)).trans_tendsto
    (tendsto_inv_nat_pow_zero 1 (by norm_num))

private theorem tendsto_zero_of_inv_mul_osc {f g : ℕ → ℂ} {ρ0 c0 t x : ℝ}
    (hrel : ∀ᶠ n : ℕ in atTop, f n = (-Complex.I) * ((n : ℂ)⁻¹ * g n))
    (hosc : (fun n : ℕ ↦ g n - Complex.I * (c0 : ℂ) *
        Complex.exp (Complex.I * (n : ℂ) * (x : ℂ) + (ρ0 : ℂ) * (t : ℂ)))
      =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2)) : Tendsto f atTop (𝓝 0) := by
  have hE : (fun n : ℕ ↦ Complex.exp (Complex.I * (n : ℂ) * (x : ℂ) + (ρ0 : ℂ) * (t : ℂ)))
      =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
    Asymptotics.isBigO_iff.mpr ⟨Real.exp (ρ0 * t), Eventually.of_forall fun _ ↦ by
      rw [Complex.norm_exp]; simp [Complex.add_re, Complex.mul_re]⟩
  exact tendsto_zero_of_inv_mul_bd hrel <|
    ((hosc.trans ((tendsto_inv_nat_pow_zero 2 (by norm_num)).isBigO_one ℝ)).add
      (hE.const_mul_left (Complex.I * (c0 : ℂ)))).congr'
      (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl

/-- Decay of `(u_n, ∂_t u_n, θ_n, ∂_x θ_n)` to `0` (`oscsol1`) and persistent leading-order
oscillations of `(∂_x u_n, ∂_x ∂_t u_n, ∂_x² θ_n)` (`oscsol2`) as `n → ∞`. -/
theorem oscSol1D_asymptotics {lam m mu kappa : ℝ} (hmu : 0 < mu) (hkap : 0 < kappa)
    {ρ₁ : ℕ → ℝ}
    (hasymp : (fun n : ℕ ↦ ρ₁ n - (r1Coeff1 lam mu + r1Coeff2 lam m mu kappa / (n : ℝ) ^ 2))
      =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 4)) (t x : ℝ) :
    (Tendsto (fun n ↦ oscSol1DU lam mu n (ρ₁ n) t x) atTop (𝓝 0) ∧
     Tendsto (fun n ↦ deriv (fun τ ↦ oscSol1DU lam mu n (ρ₁ n) τ x) t) atTop (𝓝 0) ∧
     Tendsto (fun n ↦ oscSol1DTheta lam m mu kappa n (ρ₁ n) t x) atTop (𝓝 0) ∧
     Tendsto (fun n ↦ deriv (oscSol1DTheta lam m mu kappa n (ρ₁ n) t) x) atTop (𝓝 0)) ∧
    ((fun n ↦ deriv (oscSol1DU lam mu n (ρ₁ n) t) x -
        Complex.I * (mu : ℂ) * Complex.exp (Complex.I * (n : ℂ) * x - ((lam / mu : ℝ) : ℂ) * t))
      =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) ∧
     (fun n ↦ deriv (fun y ↦ deriv (fun τ ↦ oscSol1DU lam mu n (ρ₁ n) τ y) t) x -
        Complex.I * ((-lam : ℝ) : ℂ) *
          Complex.exp (Complex.I * (n : ℂ) * x - ((lam / mu : ℝ) : ℂ) * t))
      =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) ∧
     (fun n ↦ deriv (fun y ↦ deriv (oscSol1DTheta lam m mu kappa n (ρ₁ n) t) y) x -
        Complex.I * ((m * lam / kappa : ℝ) : ℂ) *
          Complex.exp (Complex.I * (n : ℂ) * x - ((lam / mu : ℝ) : ℂ) * t))
      =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2)) := by
  have heig := eigenvector1D_asymp hmu hkap hasymp
  have hρO2 : (fun n : ℕ ↦ ρ₁ n - (-lam / mu)) =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
    isBigO_two_of_four (by simpa only [r1Coeff1_apply] using hasymp)
  have hexp_eq : ∀ n : ℕ, Complex.I * (n : ℂ) * (x : ℂ) + ((-lam / mu : ℝ) : ℂ) * (t : ℂ) =
      Complex.I * (n : ℂ) * (x : ℂ) - ((lam / mu : ℝ) : ℂ) * (t : ℂ) := fun _ ↦ by
    simp only [neg_div, Complex.ofReal_neg]; ring
  have hc0_O2 : (fun n : ℕ ↦ eigenvector1D lam m mu kappa n (ρ₁ n) 0 - mu) =O[atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
    isBigO_two_of_four (by simpa only [xi1Zero_def, Matrix.cons_val_zero] using heig 0)
  have hc1_O2 : (fun n : ℕ ↦ eigenvector1D lam m mu kappa n (ρ₁ n) 1 - (-lam)) =O[atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
    isBigO_two_of_four (by simpa [xi1Zero_def] using heig 1)
  have hc2_O2 : (fun n : ℕ ↦ (n : ℝ) ^ 2 * eigenvector1D lam m mu kappa n (ρ₁ n) 2 -
      m * lam / kappa) =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) := by
    refine ((isBigO_refl (fun n : ℕ ↦ (n : ℝ) ^ 2) atTop).mul (heig 2)).congr' ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [xi1Zero_def, xi1One_def, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        zero_add]; field_simp [hn']
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hn']
  have hd := fun (n : ℕ) (τ : ℝ) ↦ hasDerivAt_const_mul_cexp
    (((mu - lam / (mu * (n : ℝ) ^ 2) : ℝ) : ℂ)) (ρ₁ n : ℂ) τ
  have hosc_w' : (fun n ↦ deriv (oscSol1DU lam mu n (ρ₁ n) t) x -
      Complex.I * (mu : ℂ) *
        Complex.exp (Complex.I * (n : ℂ) * x + ((-lam / mu : ℝ) : ℂ) * t))
      =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) := by
    refine (osc_mode_asymp hρO2 hc0_O2 t x).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [show oscSol1DU lam mu n (ρ₁ n) = ansatzU n _ from rfl, deriv_ansatzU_x (by omega)]
    simp only [eigenvector1D_def, Matrix.cons_val_zero]; ring
  have hosc_vx' : (fun n ↦ deriv (fun y ↦ deriv (fun τ ↦ oscSol1DU lam mu n (ρ₁ n) τ y) t) x -
      Complex.I * ((-lam : ℝ) : ℂ) *
        Complex.exp (Complex.I * (n : ℂ) * x + ((-lam / mu : ℝ) : ℂ) * t))
      =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) := by
    refine (osc_mode_asymp hρO2 hc1_O2 t x).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [show oscSol1DU lam mu n (ρ₁ n) = ansatzU n _ from rfl,
      deriv_ansatzU_xt (by omega) (fun τ ↦ (hd n τ).differentiableAt), (hd n t).deriv]
    simp only [eigenvector1D_def, Matrix.cons_val_one]; push_cast; ring
  have hosc_thxx' : (fun n ↦ deriv (fun y ↦ deriv (oscSol1DTheta lam m mu kappa n (ρ₁ n) t) y) x -
      Complex.I * ((m * lam / kappa : ℝ) : ℂ) *
        Complex.exp (Complex.I * (n : ℂ) * x + ((-lam / mu : ℝ) : ℂ) * t))
      =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) := by
    refine (osc_mode_asymp hρO2 hc2_O2 t x).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [show oscSol1DTheta lam m mu kappa n (ρ₁ n) = ansatzTheta n _ from rfl, deriv_ansatzTheta_xx]
    simp only [eigenvector1D_def, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    push_cast; ring
  have hdec_u : Tendsto (fun n ↦ oscSol1DU lam mu n (ρ₁ n) t x) atTop (𝓝 0) :=
    tendsto_zero_of_inv_mul_osc (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [show oscSol1DU lam mu n (ρ₁ n) = ansatzU n _ from rfl,
        deriv_ansatzU_x (by omega), ansatzU_apply]; ring_nf; rw [Complex.I_sq]; ring) hosc_w'
  have hdec_ut : Tendsto (fun n ↦ deriv (fun τ ↦ oscSol1DU lam mu n (ρ₁ n) τ x) t) atTop (𝓝 0) :=
    tendsto_zero_of_inv_mul_osc (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [show oscSol1DU lam mu n (ρ₁ n) = ansatzU n _ from rfl,
        deriv_ansatzU_t (fun τ ↦ (hd n τ).differentiableAt),
        deriv_ansatzU_xt (by omega) (fun τ ↦ (hd n τ).differentiableAt)]
      ring_nf; rw [Complex.I_sq]; ring) hosc_vx'
  have hdec_thx : Tendsto (fun n ↦ deriv (oscSol1DTheta lam m mu kappa n (ρ₁ n) t) x) atTop (𝓝 0) :=
    tendsto_zero_of_inv_mul_osc (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [show oscSol1DTheta lam m mu kappa n (ρ₁ n) = ansatzTheta n _ from rfl,
        deriv_ansatzTheta_x, deriv_ansatzTheta_xx]
      field_simp [hn']; ring_nf; rw [Complex.I_sq]; ring) hosc_thxx'
  have hdec_th : Tendsto (fun n ↦ oscSol1DTheta lam m mu kappa n (ρ₁ n) t x) atTop (𝓝 0) :=
    tendsto_zero_of_inv_mul_bd (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [show oscSol1DTheta lam m mu kappa n (ρ₁ n) = ansatzTheta n _ from rfl,
        deriv_ansatzTheta_x, ansatzTheta_apply]; field_simp [hn']) (hdec_thx.isBigO_one ℝ)
  exact ⟨⟨hdec_u, hdec_ut, hdec_th, hdec_thx⟩,
    ⟨hosc_w'.congr' (Eventually.of_forall fun _ ↦ by dsimp only; rw [hexp_eq]) EventuallyEq.rfl,
     hosc_vx'.congr' (Eventually.of_forall fun _ ↦ by dsimp only; rw [hexp_eq]) EventuallyEq.rfl,
     hosc_thxx'.congr' (Eventually.of_forall fun _ ↦ by dsimp only; rw [hexp_eq])
       EventuallyEq.rfl⟩⟩

/-! ### 5. Subsection 2.2: 1-D Linear Viscoelasticity (`linearvisc`–`exode4`) -/

/-- Second-order 1-d linear viscoelasticity PDE (`linearvisc`): `u_tt = λ u_xx + μ u_txx`. -/
def IsLinearVisco1DSol (lam mu : ℝ) (u : ℝ → ℝ → ℂ) : Prop :=
  ∀ t x : ℝ, deriv (fun s ↦ deriv (fun τ ↦ u τ x) s) t =
    (lam : ℂ) * deriv (fun y ↦ deriv (u t) y) x +
    (mu : ℂ) * deriv (fun y ↦ deriv (fun z ↦ deriv (fun τ ↦ u τ z) t) y) x

/-- Definitional unfolding lemma for `IsLinearVisco1DSol`. -/
theorem isLinearVisco1DSol_def (lam mu : ℝ) (u : ℝ → ℝ → ℂ) :
    IsLinearVisco1DSol lam mu u ↔ ∀ t x : ℝ, deriv (fun s ↦ deriv (fun τ ↦ u τ x) s) t =
      (lam : ℂ) * deriv (fun y ↦ deriv (u t) y) x +
      (mu : ℂ) * deriv (fun y ↦ deriv (fun z ↦ deriv (fun τ ↦ u τ z) t) y) x := by rfl

/-- Amplitude ODE (`exode1`): `α'' + μ n² α' + n² λ α = 0`. -/
def IsViscoODE1DSol (lam mu : ℝ) (n : ℕ) (α : ℝ → ℂ) : Prop :=
  ∀ t : ℝ, deriv (deriv α) t + (mu : ℂ) * (n : ℂ) ^ 2 * deriv α t +
    (n : ℂ) ^ 2 * (lam : ℂ) * α t = 0

/-- Definitional unfolding lemma for `IsViscoODE1DSol`. -/
theorem isViscoODE1DSol_def (lam mu : ℝ) (n : ℕ) (α : ℝ → ℂ) :
    IsViscoODE1DSol lam mu n α ↔ ∀ t : ℝ,
      deriv (deriv α) t + (mu : ℂ) * (n : ℂ) ^ 2 * deriv α t +
        (n : ℂ) ^ 2 * (lam : ℂ) * α t = 0 := by rfl

/-- The Fourier-mode ansatz `ansatzU n α` solves (`linearvisc`) iff `α` solves (`exode1`). -/
theorem ansatz_solves_linearvisc_iff_exode1 {lam mu : ℝ} {n : ℕ} (hn : n ≠ 0)
    {α : ℝ → ℂ} (hα : Differentiable ℝ α) (hα' : Differentiable ℝ (deriv α)) :
    IsLinearVisco1DSol lam mu (ansatzU n α) ↔ IsViscoODE1DSol lam mu n α := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  constructor
  · intro h t; have h0 := h t 0
    rw [deriv_ansatzU_tt hα hα', deriv_ansatzU_xx hn, deriv_ansatzU_txx hn hα] at h0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h0
    have hmul := congr_arg (fun z ↦ (n : ℂ) * z) h0
    field_simp [hn'] at hmul; linear_combination hmul
  · intro h t x
    rw [deriv_ansatzU_tt hα hα', deriv_ansatzU_xx hn, deriv_ansatzU_txx hn hα]
    have hmul : (n : ℂ)⁻¹ * deriv (deriv α) t =
        (lam : ℂ) * (-(n : ℂ) * α t) + (mu : ℂ) * (-(n : ℂ) * deriv α t) := by
      field_simp [hn']; linear_combination h t
    linear_combination Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) * hmul

/-- Slow quadratic eigenvalue `ρ_+(n) = (μ n²/2)(-1 + √(1 - 4λ/(μ² n²)))` of (`exode1`). -/
noncomputable def viscoRootPlus (lam mu : ℝ) (n : ℕ) : ℝ :=
  (mu * (n : ℝ) ^ 2 / 2) * (-1 + Real.sqrt (1 - 4 * lam / (mu ^ 2 * (n : ℝ) ^ 2)))

/-- Definitional formula for `viscoRootPlus`. -/
@[simp] theorem viscoRootPlus_apply (lam mu : ℝ) (n : ℕ) :
    viscoRootPlus lam mu n =
      (mu * (n : ℝ) ^ 2 / 2) * (-1 + Real.sqrt (1 - 4 * lam / (mu ^ 2 * (n : ℝ) ^ 2))) := by rfl

/-- Fast quadratic eigenvalue `ρ_-(n) = (μ n²/2)(-1 - √(1 - 4λ/(μ² n²)))` of (`exode1`). -/
noncomputable def viscoRootMinus (lam mu : ℝ) (n : ℕ) : ℝ :=
  (mu * (n : ℝ) ^ 2 / 2) * (-1 - Real.sqrt (1 - 4 * lam / (mu ^ 2 * (n : ℝ) ^ 2)))

/-- Definitional formula for `viscoRootMinus`. -/
@[simp] theorem viscoRootMinus_apply (lam mu : ℝ) (n : ℕ) :
    viscoRootMinus lam mu n =
      (mu * (n : ℝ) ^ 2 / 2) * (-1 - Real.sqrt (1 - 4 * lam / (mu ^ 2 * (n : ℝ) ^ 2))) := by rfl

/-- Both `ρ_+(n)` and `ρ_-(n)` are exact roots of `ρ² + μ n² ρ + λ n² = 0` whenever
`4 λ ≤ μ² n²` and `μ ≠ 0`, `n ≠ 0`. -/
theorem viscoRoots_are_roots {lam mu : ℝ} {n : ℕ} (hmu : mu ≠ 0) (hn : n ≠ 0)
    (hdisc : 4 * lam ≤ mu ^ 2 * (n : ℝ) ^ 2) :
    (viscoRootPlus lam mu n) ^ 2 + mu * (n : ℝ) ^ 2 * viscoRootPlus lam mu n +
        lam * (n : ℝ) ^ 2 = 0 ∧
    (viscoRootMinus lam mu n) ^ 2 + mu * (n : ℝ) ^ 2 * viscoRootMinus lam mu n +
        lam * (n : ℝ) ^ 2 = 0 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hpos : 0 < mu ^ 2 * (n : ℝ) ^ 2 := by positivity
  have hsq := Real.sq_sqrt (sub_nonneg.mpr ((div_le_one hpos).mpr hdisc))
  have haux : (mu * (n : ℝ) ^ 2 / 2) ^ 2 * (1 - 4 * lam / (mu ^ 2 * (n : ℝ) ^ 2)) =
      (mu * (n : ℝ) ^ 2 / 2) ^ 2 - lam * (n : ℝ) ^ 2 := by field_simp [hmu, hn']; ring
  let c : ℝ := (mu * (n : ℝ) ^ 2 / 2) ^ 2
  refine ⟨by simp only [viscoRootPlus_apply]; linear_combination c * hsq + haux,
    by simp only [viscoRootMinus_apply]; linear_combination c * hsq + haux⟩

/-- Exact `O(n⁻⁴)` asymptotic expansions of `ρ_+(n)` and `ρ_-(n)` (`sec:ex1d`):
`ρ_+(n) = -λ/μ - λ²/(μ³ n²) + O(n⁻⁴)` and `ρ_-(n) = -μ n² + λ/μ + λ²/(μ³ n²) + O(n⁻⁴)`. -/
theorem viscoRoots_asymp {lam mu : ℝ} (hmu : 0 < mu) :
    (fun n : ℕ ↦ viscoRootPlus lam mu n - (-lam / mu - lam ^ 2 / (mu ^ 3 * (n : ℝ) ^ 2)))
      =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 4) ∧
    (fun n : ℕ ↦ viscoRootMinus lam mu n -
        (-mu * (n : ℝ) ^ 2 + lam / mu + lam ^ 2 / (mu ^ 3 * (n : ℝ) ^ 2)))
      =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 4) := by
  have hmu0 : mu ≠ 0 := ne_of_gt hmu
  let x : ℕ → ℝ := fun n ↦ 4 * lam / (mu ^ 2 * (n : ℝ) ^ 2)
  have hx0 : Tendsto x atTop (𝓝 0) := by
    have hlim' : Tendsto (fun n : ℕ ↦ (4 * lam / mu ^ 2) * (1 / (n : ℝ) ^ 2)) atTop (𝓝 0) := by
      simpa using (tendsto_inv_nat_pow_zero 2 (by norm_num)).const_mul (4 * lam / mu ^ 2)
    exact hlim'.congr fun _ ↦ by simp only [x]; ring
  have hplus : (fun n : ℕ ↦ viscoRootPlus lam mu n -
      (-lam / mu - lam ^ 2 / (mu ^ 3 * (n : ℝ) ^ 2))) =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 4) := by
    have hden_lim : Tendsto (fun n : ℕ ↦ Real.sqrt (1 - x n) + (1 - x n / 2 - (x n) ^ 2 / 8))
        atTop (𝓝 2) := by
      have hsq : Tendsto (fun n : ℕ ↦ Real.sqrt (1 - x n)) atTop (𝓝 1) := by
        simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp
          (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hx0)
      have hp : Tendsto (fun n : ℕ ↦ 1 - x n / 2 - (x n) ^ 2 / 8) atTop (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hx0.div_const 2)).sub
          ((hx0.pow 2).div_const 8)
      simpa [one_add_one_eq_two] using hsq.add hp
    have hnum_lim : Tendsto (fun n : ℕ ↦ -(4 * lam) ^ 3 / (16 * mu ^ 5) -
        (4 * lam) ^ 4 / (128 * mu ^ 7) * (1 / (n : ℝ) ^ 2))
        atTop (𝓝 (-(4 * lam) ^ 3 / (16 * mu ^ 5))) := by
      simpa using (tendsto_const_nhds (x := -(4 * lam) ^ 3 / (16 * mu ^ 5))).sub
        ((tendsto_inv_nat_pow_zero 2 (by norm_num)).const_mul ((4 * lam) ^ 4 / (128 * mu ^ 7)))
    have hquot : Tendsto (fun n : ℕ ↦
        (-(4 * lam) ^ 3 / (16 * mu ^ 5) - (4 * lam) ^ 4 / (128 * mu ^ 7) * (1 / (n : ℝ) ^ 2)) /
        (Real.sqrt (1 - x n) + (1 - x n / 2 - (x n) ^ 2 / 8)))
        atTop (𝓝 ((-(4 * lam) ^ 3 / (16 * mu ^ 5)) / 2)) := hnum_lim.div hden_lim (by norm_num)
    refine ((hquot.isBigO_one ℝ).mul
      (isBigO_refl (fun n : ℕ ↦ 1 / (n : ℝ) ^ 4) atTop)).congr'
      ?_ (Eventually.of_forall fun _ ↦ one_mul _)
    filter_upwards [hx0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      hden_lim.eventually_ne (by norm_num : (2 : ℝ) ≠ 0), eventually_ge_atTop 1] with n hxlt hdn hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsq := Real.sq_sqrt (by linarith : 0 ≤ 1 - x n)
    have hdiff : Real.sqrt (1 - x n) - (1 - x n / 2 - (x n) ^ 2 / 8) =
        ((1 - x n) - (1 - x n / 2 - (x n) ^ 2 / 8) ^ 2) /
        (Real.sqrt (1 - x n) + (1 - x n / 2 - (x n) ^ 2 / 8)) := by
      rw [eq_div_iff hdn]; linear_combination hsq
    have hrewrite : viscoRootPlus lam mu n - (-lam / mu - lam ^ 2 / (mu ^ 3 * (n : ℝ) ^ 2)) =
        mu * (n : ℝ) ^ 2 / 2 * (Real.sqrt (1 - x n) - (1 - x n / 2 - (x n) ^ 2 / 8)) := by
      simp only [viscoRootPlus_apply, x]; field_simp [hmu0, hn']; ring
    rw [hrewrite, hdiff]; simp only [x] at hdn ⊢; field_simp [hmu0, hn', hdn]; ring
  exact ⟨hplus, hplus.neg_left.congr' (Eventually.of_forall fun _ ↦ by
    simp only [viscoRootPlus_apply, viscoRootMinus_apply]; ring) EventuallyEq.rfl⟩

/-- Slowly decaying viscoelastic oscillating solution `u_n(t, x) = (1/n) exp(i n x + ρ_+(n) t)`
(`beh1`). -/
noncomputable def viscoSol1D (lam mu : ℝ) (n : ℕ) (t x : ℝ) : ℂ :=
  ansatzU n (fun τ ↦ Complex.exp ((viscoRootPlus lam mu n : ℂ) * τ)) t x

/-- Definitional evaluation lemma for `viscoSol1D`. -/
@[simp] theorem viscoSol1D_apply (lam mu : ℝ) (n : ℕ) (t x : ℝ) :
    viscoSol1D lam mu n t x =
      ansatzU n (fun τ ↦ Complex.exp ((viscoRootPlus lam mu n : ℂ) * τ)) t x := by rfl

/-- `viscoSol1D` solves (`linearvisc`) whenever `4 λ ≤ μ² n²` and `μ ≠ 0`, `n ≠ 0`. -/
theorem viscoSol1D_solves {lam mu : ℝ} {n : ℕ} (hmu : mu ≠ 0) (hn : n ≠ 0)
    (hdisc : 4 * lam ≤ mu ^ 2 * (n : ℝ) ^ 2) :
    IsLinearVisco1DSol lam mu (viscoSol1D lam mu n) := by
  let ρ := viscoRootPlus lam mu n
  let α : ℝ → ℂ := fun τ ↦ Complex.exp ((ρ : ℂ) * (τ : ℂ))
  have hα_d : ∀ t : ℝ, HasDerivAt α ((ρ : ℂ) * Complex.exp ((ρ : ℂ) * (t : ℂ))) t := fun t ↦ by
    simpa [α] using hasDerivAt_const_mul_cexp (1 : ℂ) (ρ : ℂ) t
  have hα' : deriv α = fun τ : ℝ ↦ (ρ : ℂ) * Complex.exp ((ρ : ℂ) * (τ : ℂ)) :=
    funext fun t ↦ (hα_d t).deriv
  have hα''_d : ∀ t : ℝ, HasDerivAt (deriv α)
      ((ρ : ℂ) * (ρ : ℂ) * Complex.exp ((ρ : ℂ) * (t : ℂ))) t := by
    rw [hα']; exact fun t ↦ hasDerivAt_const_mul_cexp (ρ : ℂ) (ρ : ℂ) t
  rw [show viscoSol1D lam mu n = ansatzU n α from rfl,
    ansatz_solves_linearvisc_iff_exode1 hn (fun t ↦ (hα_d t).differentiableAt)
      (fun t ↦ (hα''_d t).differentiableAt)]
  have hrootC : (ρ : ℂ) ^ 2 + (mu : ℂ) * (n : ℂ) ^ 2 * (ρ : ℂ) + (lam : ℂ) * (n : ℂ) ^ 2 = 0 := by
    exact_mod_cast (viscoRoots_are_roots hmu hn hdisc).1
  intro t; rw [(hα''_d t).deriv, (hα_d t).deriv]
  dsimp only [α]; linear_combination Complex.exp ((ρ : ℂ) * (t : ℂ)) * hrootC

/-- Decay of `u_n, v_n` to `0` (`beh1`) and persistent stationary oscillations of `∂_x u_n, ∂_x v_n`
(`beh2`) for 1-d linear viscoelasticity. -/
theorem viscoSol1D_asymptotics {lam mu : ℝ} (hmu : 0 < mu) (t x : ℝ) :
    (Tendsto (fun n ↦ viscoSol1D lam mu n t x) atTop (𝓝 0) ∧
     Tendsto (fun n ↦ deriv (fun τ ↦ viscoSol1D lam mu n τ x) t) atTop (𝓝 0)) ∧
    ((fun n ↦ deriv (viscoSol1D lam mu n t) x -
        Complex.I * Complex.exp (Complex.I * (n : ℂ) * x - ((lam / mu : ℝ) : ℂ) * t))
      =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) ∧
     (fun n ↦ deriv (fun y ↦ deriv (fun τ ↦ viscoSol1D lam mu n τ y) t) x -
        Complex.I * ((-lam / mu : ℝ) : ℂ) *
          Complex.exp (Complex.I * (n : ℂ) * x - ((lam / mu : ℝ) : ℂ) * t))
      =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2)) := by
  have hρ_sub : (fun n : ℕ ↦ viscoRootPlus lam mu n - (-lam / mu)) =O[atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
    isBigO_two_of_four (b := -lam ^ 2 / mu ^ 3)
      ((viscoRoots_asymp (lam := lam) hmu).1.congr' (Eventually.of_forall fun _ ↦ by ring)
        EventuallyEq.rfl)
  have hexp_eq : ∀ n : ℕ, Complex.I * (n : ℂ) * (x : ℂ) + ((-lam / mu : ℝ) : ℂ) * (t : ℂ) =
      Complex.I * (n : ℂ) * (x : ℂ) - ((lam / mu : ℝ) : ℂ) * (t : ℂ) := fun _ ↦ by
    simp only [neg_div, Complex.ofReal_neg]; ring
  have hd : ∀ (n : ℕ) (τ : ℝ),
      HasDerivAt (fun s : ℝ ↦ Complex.exp ((viscoRootPlus lam mu n : ℂ) * s))
      ((viscoRootPlus lam mu n : ℂ) * Complex.exp ((viscoRootPlus lam mu n : ℂ) * τ)) τ :=
    fun n τ ↦ by simpa using hasDerivAt_const_mul_cexp (1 : ℂ) (viscoRootPlus lam mu n : ℂ) τ
  have hc1 : (fun _ : ℕ ↦ (1 : ℝ) - 1) =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
    Asymptotics.isBigO_iff.mpr ⟨0, Eventually.of_forall fun _ ↦ by simp⟩
  have hosc_ux' : (fun n ↦ deriv (viscoSol1D lam mu n t) x -
      Complex.I * (1 : ℂ) *
        Complex.exp (Complex.I * (n : ℂ) * x + ((-lam / mu : ℝ) : ℂ) * t))
      =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) := by
    refine (osc_mode_asymp hρ_sub hc1 t x).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [show viscoSol1D lam mu n = ansatzU n _ from rfl, deriv_ansatzU_x (by omega)]
    simp only [Complex.ofReal_one]; ring
  have hosc_vx' : (fun n ↦ deriv (fun y ↦ deriv (fun τ ↦ viscoSol1D lam mu n τ y) t) x -
      Complex.I * ((-lam / mu : ℝ) : ℂ) *
        Complex.exp (Complex.I * (n : ℂ) * x + ((-lam / mu : ℝ) : ℂ) * t))
      =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) := by
    refine (osc_mode_asymp hρ_sub hρ_sub t x).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [show viscoSol1D lam mu n = ansatzU n _ from rfl,
      deriv_ansatzU_xt (by omega) (fun τ ↦ (hd n τ).differentiableAt), (hd n t).deriv]; ring
  have hdec_u : Tendsto (fun n ↦ viscoSol1D lam mu n t x) atTop (𝓝 0) :=
    tendsto_zero_of_inv_mul_osc (g := fun n ↦ deriv (viscoSol1D lam mu n t) x)
      (ρ0 := -lam / mu) (c0 := 1) (t := t) (x := x) (by
        filter_upwards [eventually_ge_atTop 1] with n hn
        rw [show viscoSol1D lam mu n = ansatzU n _ from rfl,
          deriv_ansatzU_x (by omega), ansatzU_apply]; ring_nf; rw [Complex.I_sq]; ring)
      (by simpa only [Complex.ofReal_one] using hosc_ux')
  have hdec_v : Tendsto (fun n ↦ deriv (fun τ ↦ viscoSol1D lam mu n τ x) t) atTop (𝓝 0) :=
    tendsto_zero_of_inv_mul_osc (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [show viscoSol1D lam mu n = ansatzU n _ from rfl,
        deriv_ansatzU_t (fun τ ↦ (hd n τ).differentiableAt),
        deriv_ansatzU_xt (by omega) (fun τ ↦ (hd n τ).differentiableAt)]
      ring_nf; rw [Complex.I_sq]; ring) hosc_vx'
  exact ⟨⟨hdec_u, hdec_v⟩,
    ⟨hosc_ux'.congr' (Eventually.of_forall fun _ ↦ by dsimp only; rw [hexp_eq, mul_one])
       EventuallyEq.rfl,
     hosc_vx'.congr' (Eventually.of_forall fun _ ↦ by dsimp only; rw [hexp_eq])
       EventuallyEq.rfl⟩⟩

/-- First-order hyperbolic–parabolic viscoelasticity system (`exode2`):
`w_t = v_x`, `v_t = λ w_x + μ v_xx`. -/
def IsLinearVisco1DFirstOrderSol (lam mu : ℝ) (w v : ℝ → ℝ → ℂ) : Prop :=
  ∀ t x : ℝ,
    deriv (fun τ ↦ w τ x) t = deriv (v t) x ∧
    deriv (fun τ ↦ v τ x) t =
      (lam : ℂ) * deriv (w t) x + (mu : ℂ) * deriv (fun y ↦ deriv (v t) y) x

/-- Definitional unfolding lemma for `IsLinearVisco1DFirstOrderSol`. -/
theorem isLinearVisco1DFirstOrderSol_def (lam mu : ℝ) (w v : ℝ → ℝ → ℂ) :
    IsLinearVisco1DFirstOrderSol lam mu w v ↔
      ∀ t x : ℝ,
        deriv (fun τ ↦ w τ x) t = deriv (v t) x ∧
        deriv (fun τ ↦ v τ x) t =
          (lam : ℂ) * deriv (w t) x + (mu : ℂ) * deriv (fun y ↦ deriv (v t) y) x := by rfl

/-- Equivalence between (`linearvisc`) and (`exode2`) with `w = ∂_x u`, `v = ∂_t u`. -/
theorem isLinearVisco1DSol_iff_firstOrder {lam mu : ℝ} {u : ℝ → ℝ → ℂ}
    (hmixed : ∀ t x,
      deriv (fun τ ↦ deriv (u τ) x) t = deriv (fun y ↦ deriv (fun τ ↦ u τ y) t) x) :
    IsLinearVisco1DSol lam mu u ↔
      IsLinearVisco1DFirstOrderSol lam mu (fun t x ↦ deriv (u t) x)
        (fun t x ↦ deriv (fun τ ↦ u τ x) t) :=
  ⟨fun h t x ↦ ⟨hmixed t x, h t x⟩, fun h t x ↦ (h t x).2⟩

/-- Purely hyperbolic 1-d system (`exode4`): `w_t = v_x`, `v_t = λ w_x`. -/
def IsLinearHyperbolic1DSol (lam : ℝ) (w v : ℝ → ℝ → ℂ) : Prop :=
  ∀ t x : ℝ,
    deriv (fun τ ↦ w τ x) t = deriv (v t) x ∧
    deriv (fun τ ↦ v τ x) t = (lam : ℂ) * deriv (w t) x

/-- Definitional unfolding lemma for `IsLinearHyperbolic1DSol`. -/
theorem isLinearHyperbolic1DSol_def (lam : ℝ) (w v : ℝ → ℝ → ℂ) :
    IsLinearHyperbolic1DSol lam w v ↔
      ∀ t x : ℝ,
        deriv (fun τ ↦ w τ x) t = deriv (v t) x ∧
        deriv (fun τ ↦ v τ x) t = (lam : ℂ) * deriv (w t) x := by rfl

/-- Propagating traveling-wave solutions `ξ_± exp(i n (x ∓ √λ t))` of the hyperbolic model
(`exode4`) with wave speeds `±√λ` and eigenvectors `ξ_±` satisfying `A ξ_± = ∓√λ ξ_±`. -/
theorem hyperbolic_traveling_wave_solves {lam : ℝ} (hlam : 0 ≤ lam) (s : ℝ) (hs : s ^ 2 = 1)
    (n : ℕ) :
    let c : ℝ := s * Real.sqrt lam
    let ξ : Fin 2 → ℝ := ![1, -c]
    (!![(0 : ℝ), 1; lam, 0] *ᵥ ξ = (-c) • ξ) ∧
    IsLinearHyperbolic1DSol lam
      (fun t x ↦ (ξ 0 : ℂ) * Complex.exp (Complex.I * (n : ℂ) * ((x : ℂ) - (c : ℂ) * (t : ℂ))))
      (fun t x ↦ (ξ 1 : ℂ) *
        Complex.exp (Complex.I * (n : ℂ) * ((x : ℂ) - (c : ℂ) * (t : ℂ)))) := by
  intro c ξ
  have hc2 : c ^ 2 = lam := by dsimp [c]; rw [mul_pow, hs, one_mul, Real.sq_sqrt hlam]
  constructor
  · ext i; fin_cases i <;> simp [ξ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linarith
  · intro t x
    have hdt : ∀ (a : ℂ), HasDerivAt
        (fun τ : ℝ ↦ a * Complex.exp (Complex.I * (n : ℂ) * ((x : ℂ) - (c : ℂ) * (τ : ℂ))))
        (a * (-Complex.I * (n : ℂ) * (c : ℂ)) *
          Complex.exp (Complex.I * (n : ℂ) * ((x : ℂ) - (c : ℂ) * (t : ℂ)))) t := fun a ↦ by
      have h1 : HasDerivAt (fun τ : ℝ ↦ (x : ℂ) - (c : ℂ) * (τ : ℂ)) (-(c : ℂ)) t := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (c : ℂ)).const_sub (x : ℂ)
      convert (h1.const_mul (Complex.I * (n : ℂ))).cexp.const_mul a using 1; ring
    have hdx : ∀ (a : ℂ), HasDerivAt
        (fun y : ℝ ↦ a * Complex.exp (Complex.I * (n : ℂ) * ((y : ℂ) - (c : ℂ) * (t : ℂ))))
        (a * (Complex.I * (n : ℂ)) *
          Complex.exp (Complex.I * (n : ℂ) * ((x : ℂ) - (c : ℂ) * (t : ℂ)))) x := fun a ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ (y : ℂ) - (c : ℂ) * (t : ℂ)) 1 x :=
        (Complex.ofRealCLM.hasDerivAt (x := x)).sub_const ((c : ℂ) * (t : ℂ))
      convert (h1.const_mul (Complex.I * (n : ℂ))).cexp.const_mul a using 1; ring
    rw [(hdt _).deriv, (hdx _).deriv, (hdt _).deriv, (hdx _).deriv]
    have hc2C : (c : ℂ) ^ 2 = (lam : ℂ) := by exact_mod_cast hc2
    simp only [ξ, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_one, Complex.ofReal_neg]
    exact ⟨by ring, by rw [← hc2C]; ring⟩

end Papers.arxiv_2404_18457
