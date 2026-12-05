module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaetan Barbet, James MacLaurin, Moshe
   Silverstein, "Large Deviations of Piecewise-Deterministic-Markov-Processes with Application
   to Stochastic Calcium Waves", arXiv:2406.12493v1, https://arxiv.org/abs/2406.12493. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12493.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Euler-Lagrange Equations and Contracted Action Functional

Formalization of Section 2 and Section 2.1 of Barbet, MacLaurin, and Silverstein
(`arXiv:2406.12493v1`):

1. **Full action functional and Lagrange-multiplier formulation**: `fullLagrangian`,
   `actionFunctional`, `augmentedLagrangian`, `augmentedActionFunctional`, partial derivatives of
   the Lagrangian with respect to $\dot{z}_\alpha$, $x^i$, and $u^j$, integration by parts on
   $[0, T]$, the directional Fréchet derivative $D\tilde{\mathcal{J}}_T(z, u, \eta) \cdot
   (w, v, \kappa)$, and equivalence with the full Euler-Lagrange ODE system and terminal
   transversality condition $\eta(T) = 0$.
2. **Contracted Lagrangian and reduced Euler-Lagrange equations**: the flux fiber
   $\Xi(\dot{x}, x, u)$ (`fluxFiber`), the contracted Lagrangian $\hat{L}(\dot{x}, x, u)$
   (`contractedLagrangianENN`, `contractedLagrangian`), proof of convexity of $\hat{L}$ in its
   first argument $\dot{x}$ (`convexOn_contractedLagrangian`), and the reduced Euler-Lagrange
   system on $(x, u, \eta)$.

## Main declarations

- `fullLagrangian`, `actionFunctional`, `augmentedLagrangian`, `augmentedActionFunctional`,
  `hasDerivAt_fullLagrangian_vel`, `hasDerivAt_fullLagrangian_conc`,
  `hasDerivAt_fullLagrangian_slow`, `hasDerivAt_log_vel_div_rate`
- `intervalIntegral_mul_deriv_eq_sub`, `firstVariation_vanishes_of_eulerLagrange`,
  `FullEulerLagrangeSystem`, `eulerLagrange_secondOrder_flux`
- `fluxFiber`, `combo_mem_fluxFiber`, `contractedLagrangianENN`, `contractedLagrangian`,
  `convexOn_contractedLagrangian`, `ReducedEulerLagrangeSystem`

## Source correspondence

- `Large-Deviations-Calcium-Channels-Final--3.tex`
  (`arXiv:2406.12493v1`):
  - Section 2 (`\label{eq: restated rate function}`–`\label{eq: EL summary 2}`): `fullLagrangian`,
    `actionFunctional`, `augmentedLagrangian`, `augmentedActionFunctional`,
    `firstVariation_vanishes_of_eulerLagrange`, `FullEulerLagrangeSystem`,
    `eulerLagrange_secondOrder_flux`.
  - Section 2.1 (`\label{eq: contracted rate function}`–`\label{eq: reduced EL 4}`): `fluxFiber`,
    `contractedLagrangianENN`, `contractedLagrangian`, `convexOn_contractedLagrangian`,
    `ReducedEulerLagrangeSystem`.

## Formalization notes

- In Section 2, the sign before $\sum_{k,j} \eta^j \partial_{x^k} A^j
  \xi^k_\alpha$ was printed as minus instead of plus (see `Papers/arxiv_2406_12493/README.md`,
  `## Formalization Notes`). `FullEulerLagrangeSystem` and `eulerLagrange_secondOrder_flux` prove
  the consistent plus sign.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set Topology
open scoped ENNReal NNReal BigOperators Interval

namespace Papers.arxiv_2406_12493

/-! ### 1. Full Lagrangian $L(q, x, u)$ and Partial Derivatives -/

section FullLagrangian

variable {M d m : ℕ} (sys : PdmpSystem M d m)

/-- The uncontracted large-deviation Lagrangian
$L(q, x, u) = \sum_{\alpha \in \mathscr{R}} \ell(q_\alpha / \lambda_\alpha(x, u))
\lambda_\alpha(x, u)$. -/
def fullLagrangian (q : Fin M → ℝ) (x : Fin d → ℝ) (u : Fin m → ℝ) : ℝ :=
  ∑ α : Fin M, reactionCost (sys.rate α x u) (q α)

/-- Definitional expansion of `fullLagrangian`. -/
theorem fullLagrangian_def (q : Fin M → ℝ) (x : Fin d → ℝ) (u : Fin m → ℝ) :
    fullLagrangian sys q x u = ∑ α : Fin M, reactionCost (sys.rate α x u) (q α) :=
  rfl

/-- Nonnegativity of `fullLagrangian` for $q_\alpha \ge 0$. -/
theorem fullLagrangian_nonneg {q : Fin M → ℝ} (hq : ∀ α, 0 ≤ q α)
    (x : Fin d → ℝ) (u : Fin m → ℝ) :
    0 ≤ fullLagrangian sys q x u :=
  Finset.sum_nonneg fun α _ ↦ reactionCost_nonneg (sys.rate_nonneg α x u) (hq α)

/-- Finite-horizon action functional $\mathcal{J}_T = \int_0^T L(\dot{z}(s), x(s), u(s))\,ds$. -/
def actionFunctional (T : ℝ) (zdot : ℝ → Fin M → ℝ) (x : ℝ → Fin d → ℝ)
    (u : ℝ → Fin m → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..T, fullLagrangian sys (zdot s) (x s) (u s)

/-- Partial derivative $\frac{\partial L}{\partial q_\alpha}(q, x, u) =
\log(q_\alpha / \lambda_\alpha(x, u))$ when $\lambda_\alpha(x, u) > 0$ and $q_\alpha > 0$. -/
theorem hasDerivAt_fullLagrangian_vel (q : Fin M → ℝ) (x : Fin d → ℝ) (u : Fin m → ℝ)
    (α : Fin M) (hlam : 0 < sys.rate α x u) (hq : 0 < q α) :
    HasDerivAt (fun v : ℝ ↦ fullLagrangian sys (Function.update q α v) x u)
      (Real.log (q α / sys.rate α x u)) (q α) := by
  have hsum : (fun v : ℝ ↦ fullLagrangian sys (Function.update q α v) x u) =
      fun v : ℝ ↦ reactionCost (sys.rate α x u) v +
        ∑ β ∈ Finset.univ.erase α, reactionCost (sys.rate β x u) (q β) := by
    ext v
    rw [fullLagrangian, ← Finset.add_sum_erase _ _ (Finset.mem_univ α)]
    simp only [Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hβ)]
  rw [hsum]
  exact (hasDerivAt_reactionCost_vel hlam hq).add_const _

/-- Partial derivative $\frac{\partial L}{\partial x^i}(q, x, u) =
\sum_{\alpha \in \mathscr{R}} \frac{\partial \lambda_\alpha}{\partial x^i}(x, u)
(1 - q_\alpha / \lambda_\alpha(x, u))$. -/
theorem hasDerivAt_fullLagrangian_conc (q : Fin M → ℝ) (x : Fin d → ℝ) (u : Fin m → ℝ)
    (i : Fin d) (dlam : Fin M → ℝ)
    (hlam : ∀ α, 0 < sys.rate α x u) (hq : ∀ α, 0 < q α)
    (hdlam : ∀ α, HasDerivAt (fun r : ℝ ↦ sys.rate α (Function.update x i r) u) (dlam α) (x i)) :
    HasDerivAt (fun r : ℝ ↦ fullLagrangian sys q (Function.update x i r) u)
      (∑ α : Fin M, dlam α * (1 - q α / sys.rate α x u)) (x i) := by
  have hterm : ∀ α : Fin M,
      HasDerivAt (fun r : ℝ ↦ reactionCost (sys.rate α (Function.update x i r) u) (q α))
        ((1 - q α / sys.rate α x u) * dlam α) (x i) := by
    intro α
    have h1 : HasDerivAt (fun r : ℝ ↦ reactionCost r (q α))
        (1 - q α / sys.rate α (Function.update x i (x i)) u)
        (sys.rate α (Function.update x i (x i)) u) := by
      rw [Function.update_eq_self]
      exact hasDerivAt_reactionCost_rate (hlam α) (hq α)
    have hcomp := HasDerivAt.comp (h₂ := fun r : ℝ ↦ reactionCost r (q α))
      (h := fun r : ℝ ↦ sys.rate α (Function.update x i r) u) (x i) h1 (hdlam α)
    rw [Function.update_eq_self] at hcomp
    exact hcomp
  have hsum := HasDerivAt.sum fun α (_ : α ∈ Finset.univ) ↦ hterm α
  have hfn : (∑ α : Fin M, fun r : ℝ ↦ reactionCost (sys.rate α (Function.update x i r) u) (q α)) =
      fun r : ℝ ↦ fullLagrangian sys q (Function.update x i r) u := by
    ext r
    simp [fullLagrangian]
  rw [hfn] at hsum
  convert hsum using 1
  refine Finset.sum_congr rfl fun α _ ↦ mul_comm _ _

/-- Partial derivative $\frac{\partial L}{\partial u^j}(q, x, u) =
\sum_{\alpha \in \mathscr{R}} \frac{\partial \lambda_\alpha}{\partial u^j}(x, u)
(1 - q_\alpha / \lambda_\alpha(x, u))$. -/
theorem hasDerivAt_fullLagrangian_slow (q : Fin M → ℝ) (x : Fin d → ℝ) (u : Fin m → ℝ)
    (j : Fin m) (dlam : Fin M → ℝ)
    (hlam : ∀ α, 0 < sys.rate α x u) (hq : ∀ α, 0 < q α)
    (hdlam : ∀ α, HasDerivAt (fun r : ℝ ↦ sys.rate α x (Function.update u j r)) (dlam α) (u j)) :
    HasDerivAt (fun r : ℝ ↦ fullLagrangian sys q x (Function.update u j r))
      (∑ α : Fin M, dlam α * (1 - q α / sys.rate α x u)) (u j) := by
  have hterm : ∀ α : Fin M,
      HasDerivAt (fun r : ℝ ↦ reactionCost (sys.rate α x (Function.update u j r)) (q α))
        ((1 - q α / sys.rate α x u) * dlam α) (u j) := by
    intro α
    have h1 : HasDerivAt (fun r : ℝ ↦ reactionCost r (q α))
        (1 - q α / sys.rate α x (Function.update u j (u j)))
        (sys.rate α x (Function.update u j (u j))) := by
      rw [Function.update_eq_self]
      exact hasDerivAt_reactionCost_rate (hlam α) (hq α)
    have hcomp := HasDerivAt.comp (h₂ := fun r : ℝ ↦ reactionCost r (q α))
      (h := fun r : ℝ ↦ sys.rate α x (Function.update u j r)) (u j) h1 (hdlam α)
    rw [Function.update_eq_self] at hcomp
    exact hcomp
  have hsum := HasDerivAt.sum fun α (_ : α ∈ Finset.univ) ↦ hterm α
  have hfn : (∑ α : Fin M, fun r : ℝ ↦ reactionCost (sys.rate α x (Function.update u j r)) (q α)) =
      fun r : ℝ ↦ fullLagrangian sys q x (Function.update u j r) := by
    ext r
    simp [fullLagrangian]
  rw [hfn] at hsum
  convert hsum using 1
  refine Finset.sum_congr rfl fun α _ ↦ mul_comm _ _

/-- Time derivative of $\log(\dot{z}_\alpha(t) / \lambda_\alpha(t))$ equals
$\frac{\ddot{z}_\alpha(t)}{\dot{z}_\alpha(t)} - \frac{\dot{\lambda}_\alpha(t)}{\lambda_\alpha(t)}$
whenever $\dot{z}_\alpha(t) > 0$ and $\lambda_\alpha(t) > 0$. -/
theorem hasDerivAt_log_vel_div_rate {zdot zddot lam lamdot : ℝ → ℝ} {t : ℝ}
    (hz : HasDerivAt zdot (zddot t) t) (hlam : HasDerivAt lam (lamdot t) t)
    (hzpos : 0 < zdot t) (hlampos : 0 < lam t) :
    HasDerivAt (fun s : ℝ ↦ Real.log (zdot s / lam s))
      (zddot t / zdot t - lamdot t / lam t) t := by
  have hdiv : HasDerivAt (fun s : ℝ ↦ zdot s / lam s)
      ((zddot t * lam t - zdot t * lamdot t) / (lam t) ^ 2) t :=
    hz.div hlam hlampos.ne'
  have hqpos : 0 < zdot t / lam t := div_pos hzpos hlampos
  have hcomp := (Real.hasDerivAt_log hqpos.ne').comp t hdiv
  have halg : (zdot t / lam t)⁻¹ * ((zddot t * lam t - zdot t * lamdot t) / (lam t) ^ 2) =
      zddot t / zdot t - lamdot t / lam t := by
    field_simp [hzpos.ne', hlampos.ne']
  rw [halg] at hcomp
  exact hcomp

end FullLagrangian

/-! ### 2. Multiplier Functional $\tilde{\mathcal{J}}_T$ and Full Euler-Lagrange Equations -/

section FullEulerLagrange

variable {M d m : ℕ} (sys : PdmpSystem M d m)

/-- Lagrange-multiplier augmented Lagrangian
$\tilde{L}(\dot{z}, x, u, \dot{u}, \eta) = L(\dot{z}, x, u) -
\sum_{i=1}^m \eta^i (\dot{u}^i - A^i(u, x))$. -/
def augmentedLagrangian (zdot : Fin M → ℝ) (x : Fin d → ℝ)
    (u udot η : Fin m → ℝ) : ℝ :=
  fullLagrangian sys zdot x u - ∑ i : Fin m, η i * (udot i - sys.drift u x i)

/-- Stoichiometric concentration trajectory
$x(t) = \hat{x}_0 + \sum_\alpha z_\alpha(t) \xi_\alpha$. -/
def stoichConcOfFlux (z : ℝ → Fin M → ℝ) (t : ℝ) (i : Fin d) : ℝ :=
  sys.initConc i + ∑ α : Fin M, z t α * sys.stoich α i

/-- Augmented action functional $\tilde{\mathcal{J}}_T(z, u, \eta)$ on $[0, T]$. -/
def augmentedActionFunctional (T : ℝ) (z zdot : ℝ → Fin M → ℝ)
    (u udot η : ℝ → Fin m → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..T,
    augmentedLagrangian sys (zdot s) (stoichConcOfFlux sys z s) (u s) (udot s) (η s)

/-- Integration by parts on $[0, T]$ for continuously differentiable trajectories:
$\int_0^T f(t)\,g'(t)\,dt = (f(T) g(T) - f(0) g(0)) - \int_0^T f'(t)\,g(t)\,dt$. -/
theorem intervalIntegral_mul_deriv_eq_sub {f f' g g' : ℝ → ℝ} {T : ℝ}
    (hf : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt f (f' t) t)
    (hg : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt g (g' t) t)
    (hf' : IntervalIntegrable f' volume 0 T)
    (hg' : IntervalIntegrable g' volume 0 T) :
    (∫ t in (0 : ℝ)..T, f t * g' t) =
      (f T * g T - f 0 * g 0) - ∫ t in (0 : ℝ)..T, f' t * g t := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hf hg hf' hg'
  linarith

/-- First variation identity along a perturbation $(w, v, \kappa)$ with boundary conditions
$w(0) = 0, w(T) = 0, v(0) = 0$: if the Euler-Lagrange residuals vanish, then the integrated
first variation equals zero. -/
theorem firstVariation_vanishes_of_eulerLagrange {T : ℝ}
    {x : ℝ → Fin d → ℝ} {u udot η etadot : ℝ → Fin m → ℝ}
    {dL_dx : ℝ → Fin d → ℝ} {dL_du : ℝ → Fin m → ℝ}
    {dL_dzdot d_dt_dL_dzdot : ℝ → Fin M → ℝ}
    {dA_dx : ℝ → Fin m → Fin d → ℝ} {dA_du : ℝ → Fin m → Fin m → ℝ}
    {w wdot : ℝ → Fin M → ℝ} {v vdot κ : ℝ → Fin m → ℝ}
    (hw0 : ∀ α, w 0 α = 0) (hwT : ∀ α, w T α = 0) (hv0 : ∀ i, v 0 i = 0)
    (hw_deriv : ∀ α, ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt (fun s ↦ w s α) (wdot t α) t)
    (hdL_deriv : ∀ α, ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun s ↦ dL_dzdot s α) (d_dt_dL_dzdot t α) t)
    (hv_deriv : ∀ i, ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt (fun s ↦ v s i) (vdot t i) t)
    (heta_deriv : ∀ i, ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt (fun s ↦ η s i) (etadot t i) t)
    (hw_int : ∀ α, IntervalIntegrable (fun t ↦ wdot t α) volume 0 T)
    (hdL_int : ∀ α, IntervalIntegrable (fun t ↦ d_dt_dL_dzdot t α) volume 0 T)
    (hv_int : ∀ i, IntervalIntegrable (fun t ↦ vdot t i) volume 0 T)
    (heta_int : ∀ i, IntervalIntegrable (fun t ↦ etadot t i) volume 0 T)
    (hEL_z : ∀ t α,
      (∑ i : Fin d, (dL_dx t i * sys.stoich α i +
        ∑ k : Fin m, η t k * dA_dx t k i * sys.stoich α i)) - d_dt_dL_dzdot t α = 0)
    (hEL_u : ∀ t i,
      dL_du t i + etadot t i + ∑ k : Fin m, η t k * dA_du t k i = 0)
    (hEL_ode : ∀ t i, udot t i - sys.drift (u t) (x t) i = 0)
    (hEL_etaT : ∀ i, η T i = 0) :
    (∑ α : Fin M, ∫ t in (0 : ℝ)..T,
      (dL_dzdot t α * wdot t α + w t α * ∑ i : Fin d,
        (dL_dx t i * sys.stoich α i + ∑ k : Fin m, η t k * dA_dx t k i * sys.stoich α i))) +
    (∑ i : Fin m, ∫ t in (0 : ℝ)..T,
      (v t i * (dL_du t i + ∑ k : Fin m, η t k * dA_du t k i) -
        η t i * vdot t i - κ t i * (udot t i - sys.drift (u t) (x t) i))) = 0 := by
  have hpart1 : ∀ α : Fin M,
      (∫ t in (0 : ℝ)..T, dL_dzdot t α * wdot t α) =
        -∫ t in (0 : ℝ)..T, d_dt_dL_dzdot t α * w t α := by
    intro α
    rw [intervalIntegral_mul_deriv_eq_sub (hdL_deriv α) (hw_deriv α) (hdL_int α) (hw_int α),
      hw0 α, hwT α]
    ring
  have hpart2 : ∀ i : Fin m,
      (∫ t in (0 : ℝ)..T, η t i * vdot t i) =
        -∫ t in (0 : ℝ)..T, etadot t i * v t i := by
    intro i
    rw [intervalIntegral_mul_deriv_eq_sub (heta_deriv i) (hv_deriv i) (heta_int i) (hv_int i),
      hEL_etaT i, hv0 i]
    ring
  have hsum1 : (∑ α : Fin M, ∫ t in (0 : ℝ)..T,
      (dL_dzdot t α * wdot t α + w t α * ∑ i : Fin d,
        (dL_dx t i * sys.stoich α i + ∑ k : Fin m, η t k * dA_dx t k i * sys.stoich α i))) = 0 := by
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    have hsplit : (∫ t in (0 : ℝ)..T,
        (dL_dzdot t α * wdot t α + w t α * ∑ i : Fin d,
          (dL_dx t i * sys.stoich α i + ∑ k : Fin m, η t k * dA_dx t k i * sys.stoich α i))) =
        (∫ t in (0 : ℝ)..T, dL_dzdot t α * wdot t α) +
        ∫ t in (0 : ℝ)..T, w t α * ∑ i : Fin d,
          (dL_dx t i * sys.stoich α i + ∑ k : Fin m, η t k * dA_dx t k i * sys.stoich α i) := by
      refine intervalIntegral.integral_add ?_ ?_
      · exact (hw_int α).continuousOn_mul
          (fun t ht ↦ (hdL_deriv α t ht).continuousAt.continuousWithinAt)
      · have hzero_fn : (fun t ↦ w t α * ∑ i : Fin d,
            (dL_dx t i * sys.stoich α i + ∑ k : Fin m, η t k * dA_dx t k i * sys.stoich α i)) =
            fun t ↦ d_dt_dL_dzdot t α * w t α := by
          ext t
          linear_combination w t α * hEL_z t α
        rw [hzero_fn]
        exact (hdL_int α).mul_continuousOn
          (fun t ht ↦ (hw_deriv α t ht).continuousAt.continuousWithinAt)
    rw [hsplit, hpart1 α]
    have hcancel : (∫ t in (0 : ℝ)..T, w t α * ∑ i : Fin d,
        (dL_dx t i * sys.stoich α i + ∑ k : Fin m, η t k * dA_dx t k i * sys.stoich α i)) =
        ∫ t in (0 : ℝ)..T, d_dt_dL_dzdot t α * w t α := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      linear_combination w t α * hEL_z t α
    rw [hcancel]
    ring
  have hsum2 : (∑ i : Fin m, ∫ t in (0 : ℝ)..T,
      (v t i * (dL_du t i + ∑ k : Fin m, η t k * dA_du t k i) -
        η t i * vdot t i - κ t i * (udot t i - sys.drift (u t) (x t) i))) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hred : (fun t ↦ v t i * (dL_du t i + ∑ k : Fin m, η t k * dA_du t k i) -
        η t i * vdot t i - κ t i * (udot t i - sys.drift (u t) (x t) i)) =
        fun t ↦ (-(etadot t i * v t i) - η t i * vdot t i) := by
      ext t
      have hu := hEL_u t i
      have hode := hEL_ode t i
      rw [hode]
      linear_combination v t i * hu
    rw [hred]
    have hsub : (∫ t in (0 : ℝ)..T, (-(etadot t i * v t i) - η t i * vdot t i)) =
        (∫ t in (0 : ℝ)..T, -(etadot t i * v t i)) - ∫ t in (0 : ℝ)..T, η t i * vdot t i := by
      refine intervalIntegral.integral_sub ?_ ?_
      · exact ((heta_int i).mul_continuousOn
          (fun t ht ↦ (hv_deriv i t ht).continuousAt.continuousWithinAt)).neg
      · exact (hv_int i).continuousOn_mul
          (fun t ht ↦ (heta_deriv i t ht).continuousAt.continuousWithinAt)
    rw [hsub, intervalIntegral.integral_neg, hpart2 i]
    ring
  rw [hsum1, hsum2, add_zero]

/-- Full Euler-Lagrange ODE and boundary-value system for $(z, x, u, \eta)$ on $[0, T]$
(Equations (24)–(30) of Section 2, with the corrected positive coupling sign on the $\eta$
term). -/
structure FullEulerLagrangeSystem (T : ℝ)
    (z zdot zddot : ℝ → Fin M → ℝ) (x : ℝ → Fin d → ℝ)
    (u udot η etadot : ℝ → Fin m → ℝ)
    (dlam_dt : ℝ → Fin M → ℝ)
    (dL_dx : ℝ → Fin d → ℝ) (dL_du : ℝ → Fin m → ℝ)
    (dA_dx : ℝ → Fin m → Fin d → ℝ) (dA_du : ℝ → Fin m → Fin m → ℝ)
    (zStar : Fin M → ℝ) : Prop where
  /-- Positivity of reaction fluxes $\dot{z}_\alpha(t) > 0$. -/
  zdot_pos : ∀ t ∈ uIcc (0 : ℝ) T, ∀ α, 0 < zdot t α
  /-- Positivity of reaction intensities $\lambda_\alpha(x(t), u(t)) > 0$. -/
  rate_pos : ∀ t ∈ uIcc (0 : ℝ) T, ∀ α, 0 < sys.rate α (x t) (u t)
  /-- Second-order flux ODE:
  $\frac{\ddot{z}_\alpha}{\dot{z}_\alpha} = \frac{1}{\lambda_\alpha}\frac{d\lambda_\alpha}{dt} +
  \sum_{i=1}^d \xi^i_\alpha \frac{\partial L}{\partial x^i} +
  \sum_{k=1}^d \sum_{j=1}^m \eta^j(t) \frac{\partial A^j}{\partial x^k} \xi^k_\alpha$. -/
  flux_ode : ∀ t ∈ uIcc (0 : ℝ) T, ∀ α,
    zddot t α / zdot t α = dlam_dt t α / sys.rate α (x t) (u t) +
      (∑ i : Fin d, sys.stoich α i * dL_dx t i) +
      ∑ k : Fin d, ∑ j : Fin m, η t j * dA_dx t j k * sys.stoich α k
  /-- Adjoint ODE $\frac{d\eta^j}{dt} = -\frac{\partial L}{\partial u^j} -
  \sum_{k=1}^m \eta^k \frac{\partial A^k}{\partial u^j}$. -/
  adjoint_ode : ∀ t ∈ uIcc (0 : ℝ) T, ∀ j,
    etadot t j = -dL_du t j - ∑ k : Fin m, η t k * dA_du t k j
  /-- Stoichiometric concentration balance
  $x^i(t) = x^i(0) + \sum_\alpha z_\alpha(t)\xi^i_\alpha$. -/
  conc_balance : ∀ t ∈ uIcc (0 : ℝ) T, ∀ i,
    x t i = x 0 i + ∑ α : Fin M, z t α * sys.stoich α i
  /-- Forward slow ODE $\dot{u}^j(t) = A^j(u(t), x(t))$. -/
  slow_ode : ∀ t ∈ uIcc (0 : ℝ) T, ∀ j, udot t j = sys.drift (u t) (x t) j
  /-- Terminal transversality condition $\eta^j(T) = 0$. -/
  adjoint_terminal : ∀ j, η T j = 0
  /-- Initial flux condition $z_\alpha(0) = 0$. -/
  flux_init : ∀ α, z 0 α = 0
  /-- Target flux condition $z_\alpha(T) = z^*_\alpha$. -/
  flux_terminal : ∀ α, z T α = zStar α
  /-- Time derivative $\frac{dz_\alpha}{dt} = \dot{z}_\alpha(t)$ along $[0, T]$. -/
  z_deriv : ∀ t ∈ uIcc (0 : ℝ) T, ∀ α, HasDerivAt (fun s ↦ z s α) (zdot t α) t
  /-- Time derivative $\frac{d\dot{z}_\alpha}{dt} = \ddot{z}_\alpha(t)$ along $[0, T]$. -/
  zdot_deriv : ∀ t ∈ uIcc (0 : ℝ) T, ∀ α, HasDerivAt (fun s ↦ zdot s α) (zddot t α) t
  /-- Time derivative $\frac{du^j}{dt} = \dot{u}^j(t)$ along $[0, T]$. -/
  u_deriv : ∀ t ∈ uIcc (0 : ℝ) T, ∀ j, HasDerivAt (fun s ↦ u s j) (udot t j) t
  /-- Time derivative $\frac{d\eta^j}{dt} = \dot{\eta}^j(t)$ along $[0, T]$. -/
  eta_deriv : ∀ t ∈ uIcc (0 : ℝ) T, ∀ j, HasDerivAt (fun s ↦ η s j) (etadot t j) t
  /-- Time derivative $\frac{d}{dt} \lambda_\alpha(x(t), u(t)) = \dot{\lambda}_\alpha(t)$
  along $[0, T]$. -/
  rate_deriv : ∀ t ∈ uIcc (0 : ℝ) T, ∀ α,
    HasDerivAt (fun s ↦ sys.rate α (x s) (u s)) (dlam_dt t α) t
  /-- Partial derivative $\frac{\partial L}{\partial x^i}(\dot{z}(t), x(t), u(t))$ along
  $[0, T]$. -/
  dL_dx_deriv : ∀ t ∈ uIcc (0 : ℝ) T, ∀ i,
    HasDerivAt (fun r : ℝ ↦ fullLagrangian sys (zdot t) (Function.update (x t) i r) (u t))
      (dL_dx t i) (x t i)
  /-- Partial derivative $\frac{\partial L}{\partial u^j}(\dot{z}(t), x(t), u(t))$ along
  $[0, T]$. -/
  dL_du_deriv : ∀ t ∈ uIcc (0 : ℝ) T, ∀ j,
    HasDerivAt (fun r : ℝ ↦ fullLagrangian sys (zdot t) (x t) (Function.update (u t) j r))
      (dL_du t j) (u t j)
  /-- Partial derivative $\frac{\partial A^j}{\partial x^k}(u(t), x(t))$ along $[0, T]$. -/
  dA_dx_deriv : ∀ t ∈ uIcc (0 : ℝ) T, ∀ j k,
    HasDerivAt (fun r : ℝ ↦ sys.drift (u t) (Function.update (x t) k r) j)
      (dA_dx t j k) (x t k)
  /-- Partial derivative $\frac{\partial A^k}{\partial u^j}(u(t), x(t))$ along $[0, T]$. -/
  dA_du_deriv : ∀ t ∈ uIcc (0 : ℝ) T, ∀ k j,
    HasDerivAt (fun r : ℝ ↦ sys.drift (Function.update (u t) j r) (x t) k)
      (dA_du t k j) (u t j)

/-- Derivation of the second-order Euler-Lagrange flux equation from the integrated momentum
equation $\frac{d}{dt} \log(\dot{z}_\alpha / \lambda_\alpha) = \sum_i \xi^i_\alpha
(\partial_{x^i} L + \sum_j \eta^j \partial_{x^i} A^j)$. -/
theorem eulerLagrange_secondOrder_flux {t : ℝ}
    {zdot zddot lam lamdot : ℝ → ℝ}
    {stoich : Fin d → ℝ} {dL_dx : Fin d → ℝ} {η : Fin m → ℝ} {dA_dx : Fin m → Fin d → ℝ}
    (hz : HasDerivAt zdot (zddot t) t) (hlam : HasDerivAt lam (lamdot t) t)
    (hzpos : 0 < zdot t) (hlampos : 0 < lam t)
    (hmom : deriv (fun s : ℝ ↦ Real.log (zdot s / lam s)) t =
      ∑ i : Fin d, (dL_dx i * stoich i + ∑ j : Fin m, η j * dA_dx j i * stoich i)) :
    zddot t / zdot t = lamdot t / lam t +
      (∑ i : Fin d, stoich i * dL_dx i) +
      ∑ k : Fin d, ∑ j : Fin m, η j * dA_dx j k * stoich k := by
  have hd := (hasDerivAt_log_vel_div_rate hz hlam hzpos hlampos).deriv
  rw [hd] at hmom
  have hsum : (∑ i : Fin d, (dL_dx i * stoich i + ∑ j : Fin m, η j * dA_dx j i * stoich i)) =
      (∑ i : Fin d, stoich i * dL_dx i) +
        ∑ k : Fin d, ∑ j : Fin m, η j * dA_dx j k * stoich k := by
    rw [Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  linarith

/-! ### 3. Contracted Lagrangian $\hat{L}(\dot{x}, x, u)$ and Convexity (Section 2.1) -/

/-- The affine fiber $\Xi(\dot{x}) = \{ q \in \mathbb{R}_{\ge 0}^M :
\sum_{\alpha \in \mathscr{R}} \xi_\alpha^p q_\alpha = \dot{x}^p \}$ of nonnegative reaction
flux rates compatible with concentration velocity $\dot{x}$. -/
def fluxFiber (xdot : Fin d → ℝ) : Set (Fin M → ℝ) :=
  { q : Fin M → ℝ | (∀ α, 0 ≤ q α) ∧ ∀ p : Fin d, ∑ α : Fin M, q α * sys.stoich α p = xdot p }

/-- Membership characterization of `fluxFiber`. -/
@[simp, grind =]
theorem mem_fluxFiber_iff {xdot : Fin d → ℝ} {q : Fin M → ℝ} :
    q ∈ fluxFiber sys xdot ↔
      (∀ α, 0 ≤ q α) ∧ ∀ p : Fin d, ∑ α : Fin M, q α * sys.stoich α p = xdot p :=
  Iff.rfl

/-- Convex combinations of elements in `fluxFiber sys xdot₁` and `fluxFiber sys xdot₂` belong
to `fluxFiber sys (a • xdot₁ + b • xdot₂)` for $a, b \ge 0$. -/
theorem combo_mem_fluxFiber {xdot₁ xdot₂ : Fin d → ℝ} {q₁ q₂ : Fin M → ℝ}
    (hq₁ : q₁ ∈ fluxFiber sys xdot₁) (hq₂ : q₂ ∈ fluxFiber sys xdot₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (fun α ↦ a * q₁ α + b * q₂ α) ∈ fluxFiber sys (a • xdot₁ + b • xdot₂) := by
  refine ⟨fun α ↦ add_nonneg (mul_nonneg ha (hq₁.1 α)) (mul_nonneg hb (hq₂.1 α)), fun p ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    mul_assoc, ← Finset.mul_sum]
  rw [hq₁.2 p, hq₂.2 p]

/-- Extended-real contracted Lagrangian $\hat{L}(\dot{x}, x, u) =
\inf \{ L(q, x, u) : q \in \Xi(\dot{x}) \}$, equal to `⊤` when $\Xi(\dot{x}) = \emptyset$. -/
def contractedLagrangianENN (xdot : Fin d → ℝ) (x : Fin d → ℝ) (u : Fin m → ℝ) : ℝ≥0∞ :=
  ⨅ (q : Fin M → ℝ) (_ : q ∈ fluxFiber sys xdot),
    ENNReal.ofReal (fullLagrangian sys q x u)

/-- Real-valued contracted Lagrangian $\hat{L}(\dot{x}, x, u) =
\inf \{ L(q, x, u) : q \in \Xi(\dot{x}) \}$. -/
def contractedLagrangian (xdot : Fin d → ℝ) (x : Fin d → ℝ) (u : Fin m → ℝ) : ℝ :=
  sInf ((fun q ↦ fullLagrangian sys q x u) '' fluxFiber sys xdot)

/-- Lower bound $0 \le L(q, x, u)$ for every $q \in \Xi(\dot{x})$, ensuring the image of
`fluxFiber` under `fullLagrangian` is bounded below. -/
theorem bddBelow_image_fluxFiber (xdot : Fin d → ℝ) (x : Fin d → ℝ) (u : Fin m → ℝ) :
    BddBelow ((fun q ↦ fullLagrangian sys q x u) '' fluxFiber sys xdot) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact fullLagrangian_nonneg sys hq.1 x u

/-- **Convexity of the contracted Lagrangian $\hat{L}(\dot{x}, x, u)$ in $\dot{x}$** (Section 2.1
Lemma): because $\Xi(\dot{x})$ is linear in $\dot{x}$ and $L(\cdot, x, u)$ is convex,
$\hat{L}(\cdot, x, u)$ is convex on the set of attainable velocities
$\{\dot{x} \mid \Xi(\dot{x}) \neq \emptyset\}$. -/
theorem convexOn_contractedLagrangian (x : Fin d → ℝ) (u : Fin m → ℝ) :
    ConvexOn ℝ { xdot : Fin d → ℝ | (fluxFiber sys xdot).Nonempty }
      (fun xdot ↦ contractedLagrangian sys xdot x u) := by
  refine ⟨?_, ?_⟩
  · rintro xdot₁ ⟨q₁, hq₁⟩ xdot₂ ⟨q₂, hq₂⟩ a b ha hb _
    exact ⟨fun α ↦ a * q₁ α + b * q₂ α, combo_mem_fluxFiber sys hq₁ hq₂ ha hb⟩
  · rintro xdot₁ hne₁ xdot₂ hne₂ a b ha hb hab
    have himg₁ : ((fun q ↦ fullLagrangian sys q x u) '' fluxFiber sys xdot₁).Nonempty :=
      hne₁.image _
    have himg₂ : ((fun q ↦ fullLagrangian sys q x u) '' fluxFiber sys xdot₂).Nonempty :=
      hne₂.image _
    have hbdd₁ := bddBelow_image_fluxFiber sys xdot₁ x u
    have hbdd₂ := bddBelow_image_fluxFiber sys xdot₂ x u
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_add] at hab
      subst hab
      simp only [zero_smul, one_smul, zero_add]
      linarith
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp only [add_zero] at hab
      subst hab
      simp only [zero_smul, one_smul, add_zero]
      linarith
    obtain ⟨_, ⟨q₁, hq₁, rfl⟩, hlt₁⟩ :=
      exists_lt_of_csInf_lt himg₁ (lt_add_of_pos_right _ (div_pos (half_pos hε) ha_pos))
    obtain ⟨_, ⟨q₂, hq₂, rfl⟩, hlt₂⟩ :=
      exists_lt_of_csInf_lt himg₂ (lt_add_of_pos_right _ (div_pos (half_pos hε) hb_pos))
    let q : Fin M → ℝ := fun α ↦ a * q₁ α + b * q₂ α
    have hq : q ∈ fluxFiber sys (a • xdot₁ + b • xdot₂) :=
      combo_mem_fluxFiber sys hq₁ hq₂ ha hb
    have hle_inf : contractedLagrangian sys (a • xdot₁ + b • xdot₂) x u ≤
        fullLagrangian sys q x u :=
      csInf_le (bddBelow_image_fluxFiber sys _ x u) ⟨q, hq, rfl⟩
    have hconvL : fullLagrangian sys q x u ≤
        a * fullLagrangian sys q₁ x u + b * fullLagrangian sys q₂ x u := by
      rw [fullLagrangian, fullLagrangian, fullLagrangian, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun α _ ↦ ?_
      rcases eq_or_lt_of_le (sys.rate_nonneg α x u) with hlam0 | hlam_pos
      · simp [← hlam0]
      · have hc := (convexOn_reactionCost_vel hlam_pos).2 (hq₁.1 α) (hq₂.1 α) ha hb hab
        simpa [q, smul_eq_mul] using hc
    have ha_mul : a * fullLagrangian sys q₁ x u <
        a * contractedLagrangian sys xdot₁ x u + ε / 2 := by
      have := mul_lt_mul_of_pos_left hlt₁ ha_pos
      rw [mul_add, mul_div_cancel₀ _ ha_pos.ne'] at this
      exact this
    have hb_mul : b * fullLagrangian sys q₂ x u <
        b * contractedLagrangian sys xdot₂ x u + ε / 2 := by
      have := mul_lt_mul_of_pos_left hlt₂ hb_pos
      rw [mul_add, mul_div_cancel₀ _ hb_pos.ne'] at this
      exact this
    simp only [smul_eq_mul]
    linarith

/-- Reduced Euler-Lagrange ODE and boundary-value system for $(x, u, \eta)$ on $[0, T]$
(Equations (37)–(41) of Section 2.1). -/
structure ReducedEulerLagrangeSystem (T : ℝ)
    (x xdot xddot : ℝ → Fin d → ℝ) (u udot η etadot : ℝ → Fin m → ℝ)
    (dLhat_dx dLhat_dxdot d_dt_dLhat_dxdot : ℝ → Fin d → ℝ)
    (dLhat_du : ℝ → Fin m → ℝ)
    (dA_dx : ℝ → Fin m → Fin d → ℝ) (dA_du : ℝ → Fin m → Fin m → ℝ)
    (d2Lhat_dxdot2 : ℝ → Fin d → Fin d → ℝ)
    (d2Lhat_dxdot_dx : ℝ → Fin d → Fin d → ℝ)
    (d2Lhat_dxdot_du : ℝ → Fin d → Fin m → ℝ) : Prop where
  /-- Reduced momentum equation
  $\frac{\partial \hat{L}}{\partial x^i} + \sum_k \eta^k \frac{\partial A^k}{\partial x^i} -
  \frac{d}{dt}\frac{\partial \hat{L}}{\partial \dot{x}^i} = 0$. -/
  conc_euler_lagrange : ∀ t ∈ uIcc (0 : ℝ) T, ∀ i,
    dLhat_dx t i + (∑ k : Fin m, η t k * dA_dx t k i) - d_dt_dLhat_dxdot t i = 0
  /-- Reduced adjoint ODE
  $\frac{\partial \hat{L}}{\partial u^j} + \frac{d\eta^j}{dt} +
  \sum_k \eta^k \frac{\partial A^k}{\partial u^j} = 0$. -/
  adjoint_ode : ∀ t ∈ uIcc (0 : ℝ) T, ∀ j,
    dLhat_du t j + etadot t j + ∑ k : Fin m, η t k * dA_du t k j = 0
  /-- Forward slow ODE $\dot{u}^j(t) = A^j(u(t), x(t))$. -/
  slow_ode : ∀ t ∈ uIcc (0 : ℝ) T, ∀ j, udot t j - sys.drift (u t) (x t) j = 0
  /-- Terminal transversality $\eta^j(T) = 0$. -/
  adjoint_terminal : ∀ j, η T j = 0
  /-- Chain-rule expansion of $\frac{d}{dt}\frac{\partial \hat{L}}{\partial \dot{x}^i}$:
  $\sum_j (\partial_{\dot{x}^i \dot{x}^j} \hat{L}\,\ddot{x}^j +
  \partial_{\dot{x}^i x^j} \hat{L}\,\dot{x}^j) +
  \sum_j \partial_{\dot{x}^i u^j} \hat{L}\,\dot{u}^j$. -/
  momentum_chain_rule : ∀ t ∈ uIcc (0 : ℝ) T, ∀ i,
    d_dt_dLhat_dxdot t i =
      (∑ j : Fin d, (d2Lhat_dxdot2 t i j * xddot t j + d2Lhat_dxdot_dx t i j * xdot t j)) +
      ∑ j : Fin m, d2Lhat_dxdot_du t i j * udot t j
  /-- Time derivative $\frac{dx^i}{dt} = \dot{x}^i(t)$ along $[0, T]$. -/
  x_deriv : ∀ t ∈ uIcc (0 : ℝ) T, ∀ i, HasDerivAt (fun s ↦ x s i) (xdot t i) t
  /-- Time derivative $\frac{d\dot{x}^i}{dt} = \ddot{x}^i(t)$ along $[0, T]$. -/
  xdot_deriv : ∀ t ∈ uIcc (0 : ℝ) T, ∀ i, HasDerivAt (fun s ↦ xdot s i) (xddot t i) t
  /-- Time derivative $\frac{du^j}{dt} = \dot{u}^j(t)$ along $[0, T]$. -/
  u_deriv : ∀ t ∈ uIcc (0 : ℝ) T, ∀ j, HasDerivAt (fun s ↦ u s j) (udot t j) t
  /-- Time derivative $\frac{d\eta^j}{dt} = \dot{\eta}^j(t)$ along $[0, T]$. -/
  eta_deriv : ∀ t ∈ uIcc (0 : ℝ) T, ∀ j, HasDerivAt (fun s ↦ η s j) (etadot t j) t
  /-- Time derivative $\frac{d}{dt} \frac{\partial \hat{L}}{\partial \dot{x}^i}$ along
  $[0, T]$. -/
  dLhat_dxdot_time_deriv : ∀ t ∈ uIcc (0 : ℝ) T, ∀ i,
    HasDerivAt (fun s ↦ dLhat_dxdot s i) (d_dt_dLhat_dxdot t i) t
  /-- Partial derivative $\frac{\partial \hat{L}}{\partial \dot{x}^i}(\dot{x}(t), x(t), u(t))$
  along $[0, T]$. -/
  dLhat_dxdot_deriv : ∀ t ∈ uIcc (0 : ℝ) T, ∀ i,
    HasDerivAt
      (fun r : ℝ ↦ contractedLagrangian sys (Function.update (xdot t) i r) (x t) (u t))
      (dLhat_dxdot t i) (xdot t i)
  /-- Partial derivative $\frac{\partial \hat{L}}{\partial x^i}(\dot{x}(t), x(t), u(t))$ along
  $[0, T]$. -/
  dLhat_dx_deriv : ∀ t ∈ uIcc (0 : ℝ) T, ∀ i,
    HasDerivAt
      (fun r : ℝ ↦ contractedLagrangian sys (xdot t) (Function.update (x t) i r) (u t))
      (dLhat_dx t i) (x t i)
  /-- Partial derivative $\frac{\partial \hat{L}}{\partial u^j}(\dot{x}(t), x(t), u(t))$ along
  $[0, T]$. -/
  dLhat_du_deriv : ∀ t ∈ uIcc (0 : ℝ) T, ∀ j,
    HasDerivAt
      (fun r : ℝ ↦ contractedLagrangian sys (xdot t) (x t) (Function.update (u t) j r))
      (dLhat_du t j) (u t j)
  /-- Partial derivative $\frac{\partial A^k}{\partial x^i}(u(t), x(t))$ along $[0, T]$. -/
  dA_dx_deriv : ∀ t ∈ uIcc (0 : ℝ) T, ∀ k i,
    HasDerivAt (fun r : ℝ ↦ sys.drift (u t) (Function.update (x t) i r) k)
      (dA_dx t k i) (x t i)
  /-- Partial derivative $\frac{\partial A^k}{\partial u^j}(u(t), x(t))$ along $[0, T]$. -/
  dA_du_deriv : ∀ t ∈ uIcc (0 : ℝ) T, ∀ k j,
    HasDerivAt (fun r : ℝ ↦ sys.drift (Function.update (u t) j r) (x t) k)
      (dA_du t k j) (u t j)
  /-- Second partial derivative
  $\frac{\partial^2 \hat{L}}{\partial \dot{x}^i \partial \dot{x}^j}(\dot{x}(t), x(t), u(t))$
  along $[0, T]$. -/
  d2Lhat_dxdot2_deriv : ∀ t ∈ uIcc (0 : ℝ) T, ∀ i j,
    HasDerivAt
      (fun s : ℝ ↦
        deriv (fun r : ℝ ↦
          contractedLagrangian sys (Function.update (Function.update (xdot t) j s) i r)
            (x t) (u t))
          (Function.update (xdot t) j s i))
      (d2Lhat_dxdot2 t i j) (xdot t j)
  /-- Mixed second partial derivative
  $\frac{\partial^2 \hat{L}}{\partial \dot{x}^i \partial x^j}(\dot{x}(t), x(t), u(t))$ along
  $[0, T]$. -/
  d2Lhat_dxdot_dx_deriv : ∀ t ∈ uIcc (0 : ℝ) T, ∀ i j,
    HasDerivAt
      (fun s : ℝ ↦
        deriv (fun r : ℝ ↦
          contractedLagrangian sys (Function.update (xdot t) i r)
            (Function.update (x t) j s) (u t))
          (xdot t i))
      (d2Lhat_dxdot_dx t i j) (x t j)
  /-- Mixed second partial derivative
  $\frac{\partial^2 \hat{L}}{\partial \dot{x}^i \partial u^j}(\dot{x}(t), x(t), u(t))$ along
  $[0, T]$. -/
  d2Lhat_dxdot_du_deriv : ∀ t ∈ uIcc (0 : ℝ) T, ∀ i j,
    HasDerivAt
      (fun s : ℝ ↦
        deriv (fun r : ℝ ↦
          contractedLagrangian sys (Function.update (xdot t) i r)
            (x t) (Function.update (u t) j s))
          (xdot t i))
      (d2Lhat_dxdot_du t i j) (u t j)

end FullEulerLagrange

end Papers.arxiv_2406_12493
