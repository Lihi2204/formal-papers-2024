module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Márcia Lemos-Silva, Sandra Vaz, Delfim F.
   M. Torres, "Exact solution for a discrete-time SIR model", arXiv:2409.09157v1,
   https://arxiv.org/abs/2409.09157v1, DOI: https://doi.org/10.1016/j.apnum.2024.09.014. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Positivity

/-!
# Nonstandard Finite Difference SIR Scheme, Qualitative Properties, Equilibria, and Exact Solution

This module formalizes Section 3 through Subsection 3.3 of Márcia Lemos-Silva, Sandra Vaz, and
Delfim F. M. Torres, *Exact solution for a discrete-time SIR model* (`arXiv:2409.09157v1`,
`Lemos-Silva_Vaz_Torres-final.tex`, lines 272–489).

We construct Mickens' nonstandard difference quotient and the nonlocal implicit and explicit
discrete-time Susceptible–Infected–Removed (SIR) schemes on canonical sequences `ℕ → ℝ` and state
space `ℝ × ℝ × ℝ`, prove their equivalence for positive parameters and positive initial
susceptible and infected populations, establish strict positivity, non-negativity, conservation of
total population, monotonicity, and boundedness, characterize all fixed points of the discrete
evolution map on the non-negative orthant and population simplex (including continuity across the
origin), and derive the closed-form product solution together with uniqueness of trajectories.

## Main declarations

- `DiscreteSIR.mickensDiffQuotient`, `DiscreteSIR.mickensDiffQuotient_one_id`,
  `DiscreteSIR.tendsto_mickensDiffQuotient_one_id`: Mickens' nonstandard finite-difference
  quotient and first-order derivative consistency for $\psi \equiv 1$ and $\phi(h) = h$.
- `DiscreteSIR.IsImplicitNSFDSIRSol`, `DiscreteSIR.nsfdStep`,
  `DiscreteSIR.IsExplicitNSFDSIRSol`, `DiscreteSIR.nsfdStep_eq_of_isExplicitNSFDSIRSol`,
  `DiscreteSIR.isImplicitNSFDSIRSol_iff_isExplicitNSFDSIRSol`: the implicit and explicit NSFD SIR
  systems, the one-step evolution map $F : \mathbb{R}^3 \to \mathbb{R}^3$, and their equivalence.
- `DiscreteSIR.pos_susceptible_and_infected_of_isImplicitNSFDSIRSol`,
  `DiscreteSIR.nonneg_and_sum_eq_of_isImplicitNSFDSIRSol`,
  `DiscreteSIR.bounded_of_isImplicitNSFDSIRSol`: strict positivity of $x_n$ and $y_n$,
  non-negativity of $(x_n, y_n, z_n)$, conservation of total population $x_n + y_n + z_n = N$, and
  population bounds.
- `DiscreteSIR.continuousOn_nsfdStep`, `DiscreteSIR.nsfdStep_equilibrium`,
  `DiscreteSIR.nsfdStep_eq_self_iff_of_pos_sum`, `DiscreteSIR.nsfdStep_eq_self_iff`,
  `DiscreteSIR.nsfdStep_eq_self_iff_mem_Icc`: continuity of $F$ on $\{x \ge 0, y \ge 0\}$ and
  complete classification of equilibrium points $(\alpha, 0, N - \alpha)$.
- `DiscreteSIR.susceptibleRatio`, `DiscreteSIR.stepRateRatio`, `DiscreteSIR.exactSusceptible`,
  `DiscreteSIR.exactInfected`, `DiscreteSIR.exactRemoved`,
  `DiscreteSIR.exactSolution_isExplicitNSFDSIRSol`,
  `DiscreteSIR.exactSolution_isImplicitNSFDSIRSol`,
  `DiscreteSIR.isExplicitNSFDSIRSol_iff_eq_exactSolution`,
  `DiscreteSIR.isImplicitNSFDSIRSol_iff_eq_exactSolution`: closed-form product formulas for the
  discrete SIR trajectories and exact solution equivalence.

## Source correspondence

- Section 3 introduction (`\label{sec3}`, equations `\label{sir:discrete}`,
  `\label{sir:disc:assump}`, `\label{sir:discrete:explicit}`, lines 272–336):
  `DiscreteSIR.mickensDiffQuotient`, `DiscreteSIR.tendsto_mickensDiffQuotient_one_id`,
  `DiscreteSIR.IsImplicitNSFDSIRSol`, `DiscreteSIR.nsfdStep`,
  `DiscreteSIR.IsExplicitNSFDSIRSol`,
  `DiscreteSIR.isImplicitNSFDSIRSol_iff_isExplicitNSFDSIRSol`.
- Subsection 3.1 (`\label{subsec1}`, Proposition `\label{thm:01}`, lines 339–364):
  `DiscreteSIR.pos_susceptible_and_infected_of_isImplicitNSFDSIRSol`,
  `DiscreteSIR.pos_susceptible_and_infected_of_isExplicitNSFDSIRSol`,
  `DiscreteSIR.nonneg_and_sum_eq_of_isImplicitNSFDSIRSol`,
  `DiscreteSIR.nonneg_and_sum_eq_of_isExplicitNSFDSIRSol`,
  `DiscreteSIR.nonneg_of_isImplicitNSFDSIRSol`, `DiscreteSIR.sum_eq_of_isImplicitNSFDSIRSol`,
  `DiscreteSIR.susceptible_succ_lt_of_isImplicitNSFDSIRSol`,
  `DiscreteSIR.removed_lt_succ_of_isImplicitNSFDSIRSol`,
  `DiscreteSIR.bounded_of_isImplicitNSFDSIRSol`.
- Subsection 3.2 (`\label{subsec2}`, lines 368–387):
  `DiscreteSIR.continuousOn_nsfdStep`, `DiscreteSIR.tendsto_nsfdStep_zero_zero`,
  `DiscreteSIR.nsfdStep_equilibrium`, `DiscreteSIR.nsfdStep_eq_self_iff_of_pos_sum`,
  `DiscreteSIR.nsfdStep_eq_self_iff`, `DiscreteSIR.nsfdStep_eq_self_iff_mem_Icc`.
- Subsection 3.3 (`\label{subsec3}`, Theorem `\label{thm:2}`, equation
  `\label{solution:discrete}`, lines 390–488):
  `DiscreteSIR.susceptibleRatio`, `DiscreteSIR.stepRateRatio`, `DiscreteSIR.stepRateRatio_self`,
  `DiscreteSIR.exactSusceptible`, `DiscreteSIR.exactInfected`, `DiscreteSIR.exactRemoved`,
  `DiscreteSIR.exactSusceptible_of_eq`, `DiscreteSIR.exactInfected_of_eq`,
  `DiscreteSIR.strictAnti_exactSusceptible`, `DiscreteSIR.strictMono_exactRemoved`,
  `DiscreteSIR.exactSolution_isExplicitNSFDSIRSol`,
  `DiscreteSIR.exactSolution_isImplicitNSFDSIRSol`,
  `DiscreteSIR.isExplicitNSFDSIRSol_iff_eq_exactSolution`,
  `DiscreteSIR.isImplicitNSFDSIRSol_iff_eq_exactSolution`.

-/

@[expose] public section

namespace Papers.arxiv_2409_09157.DiscreteSIR

/-! ### Mickens Nonstandard Finite-Difference Quotient -/

/-- Mickens' nonstandard finite-difference quotient `(f (t + h) - ψ h * f t) / φ h` approximating
the first derivative of `f` at `t` with numerator weight `ψ` and denominator function `φ`. -/
noncomputable def mickensDiffQuotient (ψ φ : ℝ → ℝ) (f : ℝ → ℝ) (t h : ℝ) : ℝ :=
  (f (t + h) - ψ h * f t) / φ h

/-- Definitional unfolding of `mickensDiffQuotient`. -/
theorem mickensDiffQuotient_def (ψ φ f : ℝ → ℝ) (t h : ℝ) :
    mickensDiffQuotient ψ φ f t h = (f (t + h) - ψ h * f t) / φ h :=
  rfl

@[simp, grind =]
theorem mickensDiffQuotient_one_id (f : ℝ → ℝ) (t h : ℝ) :
    mickensDiffQuotient 1 id f t h = (f (t + h) - f t) / h := by
  simp [mickensDiffQuotient]

/-- First-order consistency of Mickens' difference quotient with `ψ = 1` and `φ = id`: if `f` has
derivative `f'` at `t`, then `mickensDiffQuotient 1 id f t h` converges to `f'` as `h → 0` through
nonzero step sizes. -/
theorem tendsto_mickensDiffQuotient_one_id {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    Filter.Tendsto (mickensDiffQuotient 1 id f t) (nhdsWithin 0 {0}ᶜ) (nhds f') := by
  have heq : mickensDiffQuotient 1 id f t = fun h ↦ h⁻¹ * (f (t + h) - f t) := by
    ext h
    rw [mickensDiffQuotient_one_id, div_eq_inv_mul]
  rw [heq]
  exact hf.tendsto_slope_zero

/-! ### Implicit and Explicit NSFD SIR Schemes -/

/-- Predicate asserting that `(x, y, z)` satisfies the implicit nonstandard finite-difference SIR
scheme with transmission rate `b`, recovery rate `c`, and nonzero step size `h`, including
non-vanishing of `x n + y n` at every step `n`. -/
def IsImplicitNSFDSIRSol (b c h : ℝ) (x y z : ℕ → ℝ) : Prop :=
  h ≠ 0 ∧ ∀ n : ℕ, x n + y n ≠ 0 ∧
    (x (n + 1) - x n) / h = -(b * x (n + 1) * y n / (x n + y n)) ∧
    (y (n + 1) - y n) / h = b * x (n + 1) * y n / (x n + y n) - c * y (n + 1) ∧
    (z (n + 1) - z n) / h = c * y (n + 1)

/-- Definitional unfolding of `IsImplicitNSFDSIRSol`. -/
theorem isImplicitNSFDSIRSol_def (b c h : ℝ) (x y z : ℕ → ℝ) :
    IsImplicitNSFDSIRSol b c h x y z =
      (h ≠ 0 ∧ ∀ n : ℕ, x n + y n ≠ 0 ∧
        (x (n + 1) - x n) / h = -(b * x (n + 1) * y n / (x n + y n)) ∧
        (y (n + 1) - y n) / h = b * x (n + 1) * y n / (x n + y n) - c * y (n + 1) ∧
        (z (n + 1) - z n) / h = c * y (n + 1)) :=
  rfl

@[simp, grind =]
theorem isImplicitNSFDSIRSol_iff {b c h : ℝ} {x y z : ℕ → ℝ} :
    IsImplicitNSFDSIRSol b c h x y z ↔
      h ≠ 0 ∧ ∀ n : ℕ, x n + y n ≠ 0 ∧
        (x (n + 1) - x n) / h = -(b * x (n + 1) * y n / (x n + y n)) ∧
        (y (n + 1) - y n) / h = b * x (n + 1) * y n / (x n + y n) - c * y (n + 1) ∧
        (z (n + 1) - z n) / h = c * y (n + 1) :=
  Iff.rfl

/-- Any solution of the implicit NSFD SIR scheme has nonzero step size `h ≠ 0`. -/
theorem IsImplicitNSFDSIRSol.step_ne_zero {b c h : ℝ} {x y z : ℕ → ℝ}
    (hsol : IsImplicitNSFDSIRSol b c h x y z) : h ≠ 0 :=
  hsol.1

/-- Any solution of the implicit NSFD SIR scheme satisfies `x n + y n ≠ 0` at every step `n`. -/
theorem IsImplicitNSFDSIRSol.add_ne_zero {b c h : ℝ} {x y z : ℕ → ℝ}
    (hsol : IsImplicitNSFDSIRSol b c h x y z) (n : ℕ) : x n + y n ≠ 0 :=
  (hsol.2 n).1

/-- Susceptible finite-difference equation for `IsImplicitNSFDSIRSol`. -/
theorem IsImplicitNSFDSIRSol.susceptible_diff_eq {b c h : ℝ} {x y z : ℕ → ℝ}
    (hsol : IsImplicitNSFDSIRSol b c h x y z) (n : ℕ) :
    (x (n + 1) - x n) / h = -(b * x (n + 1) * y n / (x n + y n)) :=
  (hsol.2 n).2.1

/-- Infected finite-difference equation for `IsImplicitNSFDSIRSol`. -/
theorem IsImplicitNSFDSIRSol.infected_diff_eq {b c h : ℝ} {x y z : ℕ → ℝ}
    (hsol : IsImplicitNSFDSIRSol b c h x y z) (n : ℕ) :
    (y (n + 1) - y n) / h = b * x (n + 1) * y n / (x n + y n) - c * y (n + 1) :=
  (hsol.2 n).2.2.1

/-- Removed finite-difference equation for `IsImplicitNSFDSIRSol`. -/
theorem IsImplicitNSFDSIRSol.removed_diff_eq {b c h : ℝ} {x y z : ℕ → ℝ}
    (hsol : IsImplicitNSFDSIRSol b c h x y z) (n : ℕ) :
    (z (n + 1) - z n) / h = c * y (n + 1) :=
  (hsol.2 n).2.2.2

/-- One-step explicit evolution map `F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ` of the discrete-time NSFD SIR
model with parameters `b`, `c`, and step size `h`. -/
noncomputable def nsfdStep (b c h : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 * (p.1 + p.2.1) / (p.1 + p.2.1 * (1 + b * h)),
   p.2.1 * (1 + b * h) * (p.1 + p.2.1) / ((1 + c * h) * (p.1 + p.2.1 * (1 + b * h))),
   c * h * p.2.1 * (1 + b * h) * (p.1 + p.2.1) /
     ((1 + c * h) * (p.1 + p.2.1 * (1 + b * h))) + p.2.2)

/-- Definitional unfolding of `nsfdStep`. -/
theorem nsfdStep_def (b c h : ℝ) (p : ℝ × ℝ × ℝ) :
    nsfdStep b c h p =
      (p.1 * (p.1 + p.2.1) / (p.1 + p.2.1 * (1 + b * h)),
       p.2.1 * (1 + b * h) * (p.1 + p.2.1) / ((1 + c * h) * (p.1 + p.2.1 * (1 + b * h))),
       c * h * p.2.1 * (1 + b * h) * (p.1 + p.2.1) /
         ((1 + c * h) * (p.1 + p.2.1 * (1 + b * h))) + p.2.2) :=
  rfl

@[simp, grind =]
theorem nsfdStep_fst (b c h : ℝ) (p : ℝ × ℝ × ℝ) :
    (nsfdStep b c h p).1 = p.1 * (p.1 + p.2.1) / (p.1 + p.2.1 * (1 + b * h)) :=
  rfl

@[simp, grind =]
theorem nsfdStep_snd_fst (b c h : ℝ) (p : ℝ × ℝ × ℝ) :
    (nsfdStep b c h p).2.1 =
      p.2.1 * (1 + b * h) * (p.1 + p.2.1) / ((1 + c * h) * (p.1 + p.2.1 * (1 + b * h))) :=
  rfl

@[simp, grind =]
theorem nsfdStep_snd_snd (b c h : ℝ) (p : ℝ × ℝ × ℝ) :
    (nsfdStep b c h p).2.2 =
      c * h * p.2.1 * (1 + b * h) * (p.1 + p.2.1) /
        ((1 + c * h) * (p.1 + p.2.1 * (1 + b * h))) + p.2.2 :=
  rfl

/-- The removed component of `nsfdStep b c h p` equals `c * h * (nsfdStep b c h p).2.1 + p.2.2`. -/
theorem nsfdStep_snd_snd_eq_add (b c h : ℝ) (p : ℝ × ℝ × ℝ) :
    (nsfdStep b c h p).2.2 = c * h * (nsfdStep b c h p).2.1 + p.2.2 := by
  simp only [nsfdStep_snd_snd, nsfdStep_snd_fst]
  rw [← mul_div_assoc]
  ring_nf

/-- Predicate asserting that `(x, y, z)` satisfies the explicit rational NSFD SIR recurrence with
non-vanishing denominators `1 + c * h ≠ 0` and `x n + y n * (1 + b * h) ≠ 0` at every step `n`. -/
def IsExplicitNSFDSIRSol (b c h : ℝ) (x y z : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 1 + c * h ≠ 0 ∧ x n + y n * (1 + b * h) ≠ 0 ∧
    x (n + 1) = x n * (x n + y n) / (x n + y n * (1 + b * h)) ∧
    y (n + 1) = y n * (1 + b * h) * (x n + y n) /
      ((1 + c * h) * (x n + y n * (1 + b * h))) ∧
    z (n + 1) = c * h * y n * (1 + b * h) * (x n + y n) /
      ((1 + c * h) * (x n + y n * (1 + b * h))) + z n

/-- Definitional unfolding of `IsExplicitNSFDSIRSol`. -/
theorem isExplicitNSFDSIRSol_def (b c h : ℝ) (x y z : ℕ → ℝ) :
    IsExplicitNSFDSIRSol b c h x y z =
      (∀ n : ℕ, 1 + c * h ≠ 0 ∧ x n + y n * (1 + b * h) ≠ 0 ∧
        x (n + 1) = x n * (x n + y n) / (x n + y n * (1 + b * h)) ∧
        y (n + 1) = y n * (1 + b * h) * (x n + y n) /
          ((1 + c * h) * (x n + y n * (1 + b * h))) ∧
        z (n + 1) = c * h * y n * (1 + b * h) * (x n + y n) /
          ((1 + c * h) * (x n + y n * (1 + b * h))) + z n) :=
  rfl

@[simp, grind =]
theorem isExplicitNSFDSIRSol_iff {b c h : ℝ} {x y z : ℕ → ℝ} :
    IsExplicitNSFDSIRSol b c h x y z ↔
      ∀ n : ℕ, 1 + c * h ≠ 0 ∧ x n + y n * (1 + b * h) ≠ 0 ∧
        x (n + 1) = x n * (x n + y n) / (x n + y n * (1 + b * h)) ∧
        y (n + 1) = y n * (1 + b * h) * (x n + y n) /
          ((1 + c * h) * (x n + y n * (1 + b * h))) ∧
        z (n + 1) = c * h * y n * (1 + b * h) * (x n + y n) /
          ((1 + c * h) * (x n + y n * (1 + b * h))) + z n :=
  Iff.rfl

/-- Any solution of the explicit NSFD SIR scheme satisfies `1 + c * h ≠ 0`. -/
theorem IsExplicitNSFDSIRSol.one_add_mul_ne_zero {b c h : ℝ} {x y z : ℕ → ℝ}
    (hsol : IsExplicitNSFDSIRSol b c h x y z) : 1 + c * h ≠ 0 :=
  (hsol 0).1

/-- Any solution of the explicit NSFD SIR scheme satisfies `x n + y n * (1 + b * h) ≠ 0`. -/
theorem IsExplicitNSFDSIRSol.denom_ne_zero {b c h : ℝ} {x y z : ℕ → ℝ}
    (hsol : IsExplicitNSFDSIRSol b c h x y z) (n : ℕ) : x n + y n * (1 + b * h) ≠ 0 :=
  (hsol n).2.1

/-- Susceptible recurrence equation for `IsExplicitNSFDSIRSol`. -/
theorem IsExplicitNSFDSIRSol.susceptible_succ_eq {b c h : ℝ} {x y z : ℕ → ℝ}
    (hsol : IsExplicitNSFDSIRSol b c h x y z) (n : ℕ) :
    x (n + 1) = x n * (x n + y n) / (x n + y n * (1 + b * h)) :=
  (hsol n).2.2.1

/-- Infected recurrence equation for `IsExplicitNSFDSIRSol`. -/
theorem IsExplicitNSFDSIRSol.infected_succ_eq {b c h : ℝ} {x y z : ℕ → ℝ}
    (hsol : IsExplicitNSFDSIRSol b c h x y z) (n : ℕ) :
    y (n + 1) = y n * (1 + b * h) * (x n + y n) /
      ((1 + c * h) * (x n + y n * (1 + b * h))) :=
  (hsol n).2.2.2.1

/-- Removed recurrence equation for `IsExplicitNSFDSIRSol`. -/
theorem IsExplicitNSFDSIRSol.removed_succ_eq {b c h : ℝ} {x y z : ℕ → ℝ}
    (hsol : IsExplicitNSFDSIRSol b c h x y z) (n : ℕ) :
    z (n + 1) = c * h * y n * (1 + b * h) * (x n + y n) /
      ((1 + c * h) * (x n + y n * (1 + b * h))) + z n :=
  (hsol n).2.2.2.2

/-- Every trajectory of `IsExplicitNSFDSIRSol` evolves by applying `nsfdStep b c h` at each step. -/
theorem nsfdStep_eq_of_isExplicitNSFDSIRSol {b c h : ℝ} {x y z : ℕ → ℝ}
    (hsol : IsExplicitNSFDSIRSol b c h x y z) (n : ℕ) :
    (x (n + 1), y (n + 1), z (n + 1)) = nsfdStep b c h (x n, y n, z n) := by
  rcases hsol n with ⟨_, _, hx, hy, hz⟩
  ext <;> simp [nsfdStep, hx, hy, hz]

/-- Every trajectory of `IsExplicitNSFDSIRSol` coincides with the `n`-fold iterate of
`nsfdStep b c h` from `(x 0, y 0, z 0)`. -/
theorem orbit_eq_iterate_nsfdStep_of_isExplicitNSFDSIRSol {b c h : ℝ} {x y z : ℕ → ℝ}
    (hsol : IsExplicitNSFDSIRSol b c h x y z) (n : ℕ) :
    (x n, y n, z n) = (nsfdStep b c h)^[n] (x 0, y 0, z 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    exact nsfdStep_eq_of_isExplicitNSFDSIRSol hsol n

/-- Single-step algebraic reduction from the implicit NSFD equations to the explicit rational
formulas whenever `h`, `1 + c * h`, `x + y`, and `x + y * (1 + b * h)` are nonzero. -/
private lemma explicit_step_of_implicit_step {b c h x₀ y₀ z₀ x₁ y₁ z₁ : ℝ}
    (hh : h ≠ 0) (hch : 1 + c * h ≠ 0) (hxy : x₀ + y₀ ≠ 0)
    (hden : x₀ + y₀ * (1 + b * h) ≠ 0)
    (hx : (x₁ - x₀) / h = -(b * x₁ * y₀ / (x₀ + y₀)))
    (hy : (y₁ - y₀) / h = b * x₁ * y₀ / (x₀ + y₀) - c * y₁)
    (hz : (z₁ - z₀) / h = c * y₁) :
    x₁ = x₀ * (x₀ + y₀) / (x₀ + y₀ * (1 + b * h)) ∧
      y₁ = y₀ * (1 + b * h) * (x₀ + y₀) / ((1 + c * h) * (x₀ + y₀ * (1 + b * h))) ∧
      z₁ = c * h * y₀ * (1 + b * h) * (x₀ + y₀) /
        ((1 + c * h) * (x₀ + y₀ * (1 + b * h))) + z₀ := by
  have hx_lin : x₁ * (x₀ + y₀ * (1 + b * h)) = x₀ * (x₀ + y₀) := by
    have hx' : (x₁ - x₀) * (x₀ + y₀) = h * -(b * x₁ * y₀) := by
      have h1 : x₁ - x₀ = -(b * x₁ * y₀ / (x₀ + y₀)) * h := (div_eq_iff hh).1 hx
      calc
        (x₁ - x₀) * (x₀ + y₀) = -(b * x₁ * y₀ / (x₀ + y₀)) * h * (x₀ + y₀) := by rw [h1]
        _ = -(b * x₁ * y₀ / (x₀ + y₀) * (x₀ + y₀)) * h := by ring
        _ = -(b * x₁ * y₀) * h := by rw [div_mul_cancel₀ _ hxy]
        _ = h * -(b * x₁ * y₀) := by ring
    linarith
  have hx₁ : x₁ = x₀ * (x₀ + y₀) / (x₀ + y₀ * (1 + b * h)) :=
    (eq_div_iff hden).2 hx_lin
  have hy_lin : y₁ * ((1 + c * h) * (x₀ + y₀ * (1 + b * h))) =
      y₀ * (1 + b * h) * (x₀ + y₀) := by
    have hbx : b * x₁ * y₀ / (x₀ + y₀) = b * x₀ * y₀ / (x₀ + y₀ * (1 + b * h)) := by
      rw [hx₁]
      have h1 : b * (x₀ * (x₀ + y₀) / (x₀ + y₀ * (1 + b * h))) * y₀ =
          (b * x₀ * y₀ / (x₀ + y₀ * (1 + b * h))) * (x₀ + y₀) := by ring
      rw [h1, mul_div_cancel_right₀ _ hxy]
    have hy1 : y₁ - y₀ = (b * x₀ * y₀ / (x₀ + y₀ * (1 + b * h)) - c * y₁) * h := by
      rw [← hbx]
      exact (div_eq_iff hh).1 hy
    calc
      y₁ * ((1 + c * h) * (x₀ + y₀ * (1 + b * h)))
          = (y₀ + (y₁ - y₀) + c * y₁ * h) * (x₀ + y₀ * (1 + b * h)) := by ring
      _ = (y₀ + b * x₀ * y₀ * h / (x₀ + y₀ * (1 + b * h))) * (x₀ + y₀ * (1 + b * h)) := by
            rw [hy1]; ring
      _ = y₀ * (x₀ + y₀ * (1 + b * h)) +
            b * x₀ * y₀ * h / (x₀ + y₀ * (1 + b * h)) * (x₀ + y₀ * (1 + b * h)) := by ring
      _ = y₀ * (x₀ + y₀ * (1 + b * h)) + b * x₀ * y₀ * h := by
            rw [div_mul_cancel₀ _ hden]
      _ = y₀ * (1 + b * h) * (x₀ + y₀) := by ring
  have hy₁ : y₁ = y₀ * (1 + b * h) * (x₀ + y₀) /
      ((1 + c * h) * (x₀ + y₀ * (1 + b * h))) :=
    (eq_div_iff (mul_ne_zero hch hden)).2 hy_lin
  have hz₁ : z₁ = c * h * y₀ * (1 + b * h) * (x₀ + y₀) /
      ((1 + c * h) * (x₀ + y₀ * (1 + b * h))) + z₀ := by
    have hz1 : z₁ - z₀ = c * y₁ * h := (div_eq_iff hh).1 hz
    have hz2 : z₁ = c * h * y₁ + z₀ := by linarith
    rw [hz2, hy₁, ← mul_div_assoc]
    ring_nf
  exact ⟨hx₁, hy₁, hz₁⟩

/-- Single-step algebraic reduction from the explicit NSFD formulas back to the implicit
finite-difference equations whenever `h`, `1 + c * h`, `x + y`, and `x + y * (1 + b * h)` are
nonzero. -/
private lemma implicit_step_of_explicit_step {b c h x₀ y₀ z₀ x₁ y₁ z₁ : ℝ}
    (hh : h ≠ 0) (hch : 1 + c * h ≠ 0) (hxy : x₀ + y₀ ≠ 0)
    (hden : x₀ + y₀ * (1 + b * h) ≠ 0)
    (hx₁ : x₁ = x₀ * (x₀ + y₀) / (x₀ + y₀ * (1 + b * h)))
    (hy₁ : y₁ = y₀ * (1 + b * h) * (x₀ + y₀) / ((1 + c * h) * (x₀ + y₀ * (1 + b * h))))
    (hz₁ : z₁ = c * h * y₀ * (1 + b * h) * (x₀ + y₀) /
      ((1 + c * h) * (x₀ + y₀ * (1 + b * h))) + z₀) :
    (x₁ - x₀) / h = -(b * x₁ * y₀ / (x₀ + y₀)) ∧
      (y₁ - y₀) / h = b * x₁ * y₀ / (x₀ + y₀) - c * y₁ ∧
      (z₁ - z₀) / h = c * y₁ := by
  have hbx : b * x₁ * y₀ / (x₀ + y₀) = b * x₀ * y₀ / (x₀ + y₀ * (1 + b * h)) := by
    rw [hx₁]
    have h1 : b * (x₀ * (x₀ + y₀) / (x₀ + y₀ * (1 + b * h))) * y₀ =
        (b * x₀ * y₀ / (x₀ + y₀ * (1 + b * h))) * (x₀ + y₀) := by ring
    rw [h1, mul_div_cancel_right₀ _ hxy]
  refine ⟨?_, ?_, ?_⟩
  · rw [hbx, div_eq_iff hh]
    rw [hx₁, sub_eq_iff_eq_add]
    symm
    rw [eq_div_iff hden]
    have h2 : (-(b * x₀ * y₀ / (x₀ + y₀ * (1 + b * h))) * h + x₀) * (x₀ + y₀ * (1 + b * h)) =
        -(b * x₀ * y₀ / (x₀ + y₀ * (1 + b * h)) * (x₀ + y₀ * (1 + b * h))) * h +
          x₀ * (x₀ + y₀ * (1 + b * h)) := by ring
    rw [h2, div_mul_cancel₀ _ hden]
    ring
  · rw [hbx, div_eq_iff hh]
    have hy_mul : y₁ * (1 + c * h) = y₀ * (1 + b * h) * (x₀ + y₀) / (x₀ + y₀ * (1 + b * h)) := by
      rw [hy₁, div_mul_eq_mul_div]
      have h1 : y₀ * (1 + b * h) * (x₀ + y₀) * (1 + c * h) /
          ((1 + c * h) * (x₀ + y₀ * (1 + b * h))) =
          (1 + c * h) * (y₀ * (1 + b * h) * (x₀ + y₀)) /
            ((1 + c * h) * (x₀ + y₀ * (1 + b * h))) := by ring
      rw [h1, mul_div_mul_left _ _ hch]
    have hdiff : y₁ * (1 + c * h) - y₀ = b * x₀ * y₀ * h / (x₀ + y₀ * (1 + b * h)) := by
      rw [hy_mul, sub_eq_iff_eq_add]
      rw [div_eq_iff hden]
      have h2 : (b * x₀ * y₀ * h / (x₀ + y₀ * (1 + b * h)) + y₀) * (x₀ + y₀ * (1 + b * h)) =
          b * x₀ * y₀ * h / (x₀ + y₀ * (1 + b * h)) * (x₀ + y₀ * (1 + b * h)) +
            y₀ * (x₀ + y₀ * (1 + b * h)) := by ring
      rw [h2, div_mul_cancel₀ _ hden]
      ring
    calc
      y₁ - y₀ = (y₁ * (1 + c * h) - y₀) - c * y₁ * h := by ring
      _ = b * x₀ * y₀ * h / (x₀ + y₀ * (1 + b * h)) - c * y₁ * h := by rw [hdiff]
      _ = (b * x₀ * y₀ / (x₀ + y₀ * (1 + b * h)) - c * y₁) * h := by ring
  · rw [div_eq_iff hh, hz₁, hy₁]
    ring

/-- For positive parameters `b, c, h > 0` and positive initial susceptible and infected counts
`x 0 > 0`, `y 0 > 0`, every solution of the explicit NSFD SIR scheme keeps `x n > 0` and `y n > 0`
for all `n : ℕ`. -/
theorem pos_susceptible_and_infected_of_isExplicitNSFDSIRSol {b c h : ℝ} {x y z : ℕ → ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx0 : 0 < x 0) (hy0 : 0 < y 0)
    (hsol : IsExplicitNSFDSIRSol b c h x y z) :
    ∀ n : ℕ, 0 < x n ∧ 0 < y n := by
  intro n
  induction n with
  | zero => exact ⟨hx0, hy0⟩
  | succ n ih =>
    rcases ih with ⟨hxn, hyn⟩
    rcases hsol n with ⟨_, _, hx_eq, hy_eq, _⟩
    have hbh : 0 < 1 + b * h := by positivity
    have hch : 0 < 1 + c * h := by positivity
    have hden : 0 < x n + y n * (1 + b * h) := by positivity
    rw [hx_eq, hy_eq]
    exact ⟨by positivity, by positivity⟩

/-- For positive parameters `b, c, h > 0` and positive initial susceptible and infected counts
`x 0 > 0`, `y 0 > 0`, every solution of the implicit NSFD SIR scheme keeps `x n > 0` and `y n > 0`
for all `n : ℕ`. -/
theorem pos_susceptible_and_infected_of_isImplicitNSFDSIRSol {b c h : ℝ} {x y z : ℕ → ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx0 : 0 < x 0) (hy0 : 0 < y 0)
    (hsol : IsImplicitNSFDSIRSol b c h x y z) :
    ∀ n : ℕ, 0 < x n ∧ 0 < y n := by
  intro n
  induction n with
  | zero => exact ⟨hx0, hy0⟩
  | succ n ih =>
    rcases ih with ⟨hxn, hyn⟩
    rcases hsol.2 n with ⟨hxy, hx_eq, hy_eq, hz_eq⟩
    have hbh : 0 < 1 + b * h := by positivity
    have hch : 0 < 1 + c * h := by positivity
    have hden : 0 < x n + y n * (1 + b * h) := by positivity
    rcases explicit_step_of_implicit_step hsol.1 hch.ne' hxy hden.ne' hx_eq hy_eq hz_eq with
      ⟨hx₁, hy₁, _⟩
    rw [hx₁, hy₁]
    exact ⟨by positivity, by positivity⟩

/-- For positive parameters `b, c, h > 0` and positive initial values `x 0 > 0`, `y 0 > 0`, the
implicit NSFD SIR scheme and the explicit rational NSFD SIR scheme are equivalent. -/
theorem isImplicitNSFDSIRSol_iff_isExplicitNSFDSIRSol {b c h : ℝ} {x y z : ℕ → ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx0 : 0 < x 0) (hy0 : 0 < y 0) :
    IsImplicitNSFDSIRSol b c h x y z ↔ IsExplicitNSFDSIRSol b c h x y z := by
  have hbh : 0 < 1 + b * h := by positivity
  have hch : 0 < 1 + c * h := by positivity
  constructor
  · intro himp n
    rcases pos_susceptible_and_infected_of_isImplicitNSFDSIRSol hb hc hh hx0 hy0 himp n with
      ⟨hxn, hyn⟩
    have hden : 0 < x n + y n * (1 + b * h) := by positivity
    rcases himp.2 n with ⟨hxy, hx_eq, hy_eq, hz_eq⟩
    rcases explicit_step_of_implicit_step himp.1 hch.ne' hxy hden.ne' hx_eq hy_eq hz_eq with
      ⟨hx₁, hy₁, hz₁⟩
    exact ⟨hch.ne', hden.ne', hx₁, hy₁, hz₁⟩
  · intro hexp
    refine ⟨hh.ne', fun n ↦ ?_⟩
    rcases pos_susceptible_and_infected_of_isExplicitNSFDSIRSol hb hc hh hx0 hy0 hexp n with
      ⟨hxn, hyn⟩
    have hxy : 0 < x n + y n := by positivity
    rcases hexp n with ⟨hch_ne, hden_ne, hx₁, hy₁, hz₁⟩
    exact ⟨hxy.ne', implicit_step_of_explicit_step hh.ne' hch_ne hxy.ne' hden_ne hx₁ hy₁ hz₁⟩

/-! ### Subsection 3.1: Non-Negativity, Constant Population, Monotonicity, and Boundedness -/

/-- The one-step map `nsfdStep b c h` maps the non-negative orthant into itself for
`b, c, h ≥ 0`. -/
theorem nsfdStep_nonneg {b c h : ℝ} {p : ℝ × ℝ × ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hh : 0 ≤ h)
    (hx : 0 ≤ p.1) (hy : 0 ≤ p.2.1) (hz : 0 ≤ p.2.2) :
    0 ≤ (nsfdStep b c h p).1 ∧ 0 ≤ (nsfdStep b c h p).2.1 ∧ 0 ≤ (nsfdStep b c h p).2.2 := by
  simp only [nsfdStep_fst, nsfdStep_snd_fst, nsfdStep_snd_snd]
  exact ⟨by positivity, by positivity, by positivity⟩

/-- Algebraic conservation identity summing the three rational terms of `nsfdStep` when
`1 + c * h ≠ 0` and `x + y * (1 + b * h) ≠ 0`. -/
private lemma nsfd_fraction_sum {b c h x y : ℝ}
    (hch : 1 + c * h ≠ 0) (hden : x + y * (1 + b * h) ≠ 0) :
    x * (x + y) / (x + y * (1 + b * h)) +
      (y * (1 + b * h) * (x + y) / ((1 + c * h) * (x + y * (1 + b * h))) +
        c * h * y * (1 + b * h) * (x + y) / ((1 + c * h) * (x + y * (1 + b * h)))) =
      x + y := by
  rw [← add_div]
  have hnum : y * (1 + b * h) * (x + y) + c * h * y * (1 + b * h) * (x + y) =
      (1 + c * h) * (y * (1 + b * h) * (x + y)) := by ring
  rw [hnum, mul_div_mul_left _ _ hch, ← add_div]
  have hnum2 : x * (x + y) + y * (1 + b * h) * (x + y) =
      (x + y * (1 + b * h)) * (x + y) := by ring
  exact (div_eq_iff hden).2 (hnum2.trans (mul_comm _ _))

/-- The one-step map `nsfdStep b c h` preserves the total population `p.1 + p.2.1 + p.2.2` across
the entire half-space `{p | 0 ≤ p.1 ∧ 0 ≤ p.2.1}` for `b, c, h ≥ 0`. -/
theorem nsfdStep_sum_eq {b c h : ℝ} {p : ℝ × ℝ × ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hh : 0 ≤ h) (hx : 0 ≤ p.1) (hy : 0 ≤ p.2.1) :
    (nsfdStep b c h p).1 + (nsfdStep b c h p).2.1 + (nsfdStep b c h p).2.2 =
      p.1 + p.2.1 + p.2.2 := by
  rcases eq_or_lt_of_le (add_nonneg hx hy) with hzero | hpos
  · have hx0 : p.1 = 0 := by linarith
    have hy0 : p.2.1 = 0 := by linarith
    simp [nsfdStep, hx0, hy0]
  · have hch : 0 < 1 + c * h := by positivity
    have hybh : 0 ≤ p.2.1 * (b * h) := by positivity
    have hden : 0 < p.1 + p.2.1 * (1 + b * h) := by linarith
    simp only [nsfdStep_fst, nsfdStep_snd_fst, nsfdStep_snd_snd]
    have hsum := nsfd_fraction_sum (x := p.1) (y := p.2.1) hch.ne' hden.ne'
    linarith

/-- Every solution of `IsImplicitNSFDSIRSol` conserves `x n + y n + z n = x 0 + y 0 + z 0`. -/
theorem sum_eq_initial_of_isImplicitNSFDSIRSol {b c h : ℝ} {x y z : ℕ → ℝ}
    (hsol : IsImplicitNSFDSIRSol b c h x y z) (n : ℕ) :
    x n + y n + z n = x 0 + y 0 + z 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases hsol.2 n with ⟨_, hx_eq, hy_eq, hz_eq⟩
    have hdiff : ((x (n + 1) + y (n + 1) + z (n + 1)) - (x n + y n + z n)) / h = 0 := by
      have hsplit : ((x (n + 1) + y (n + 1) + z (n + 1)) - (x n + y n + z n)) / h =
          (x (n + 1) - x n) / h + (y (n + 1) - y n) / h + (z (n + 1) - z n) / h := by
        ring
      rw [hsplit, hx_eq, hy_eq, hz_eq]
      ring
    have hstep : x (n + 1) + y (n + 1) + z (n + 1) - (x n + y n + z n) = 0 :=
      (div_eq_zero_iff.1 hdiff).resolve_right hsol.1
    linarith

/-- Every solution of `IsImplicitNSFDSIRSol` with initial state `(x₀, y₀, z₀)` conserves the total
population `x n + y n + z n = x₀ + y₀ + z₀` for all `n : ℕ`. -/
theorem sum_eq_of_isImplicitNSFDSIRSol {b c h x₀ y₀ z₀ : ℝ} {x y z : ℕ → ℝ}
    (hsol : IsImplicitNSFDSIRSol b c h x y z)
    (hx0 : x 0 = x₀) (hy0 : y 0 = y₀) (hz0 : z 0 = z₀) (n : ℕ) :
    x n + y n + z n = x₀ + y₀ + z₀ := by
  rw [sum_eq_initial_of_isImplicitNSFDSIRSol hsol n, hx0, hy0, hz0]

/-- Expresses the removed compartment `z n` of an implicit NSFD SIR solution in terms of total
population and the susceptible and infected compartments. -/
theorem removed_eq_sub_of_isImplicitNSFDSIRSol {b c h x₀ y₀ z₀ : ℝ} {x y z : ℕ → ℝ}
    (hsol : IsImplicitNSFDSIRSol b c h x y z)
    (hx0 : x 0 = x₀) (hy0 : y 0 = y₀) (hz0 : z 0 = z₀) (n : ℕ) :
    z n = (x₀ + y₀ + z₀) - x n - y n := by
  have hsum := sum_eq_of_isImplicitNSFDSIRSol hsol hx0 hy0 hz0 n
  linarith

/-- Every solution of `IsExplicitNSFDSIRSol` conserves `x n + y n + z n = x 0 + y 0 + z 0`. -/
theorem sum_eq_initial_of_isExplicitNSFDSIRSol {b c h : ℝ} {x y z : ℕ → ℝ}
    (hsol : IsExplicitNSFDSIRSol b c h x y z) (n : ℕ) :
    x n + y n + z n = x 0 + y 0 + z 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases hsol n with ⟨hch, hden, hx_eq, hy_eq, hz_eq⟩
    have hstep : x (n + 1) + y (n + 1) + z (n + 1) = x n + y n + z n := by
      rw [hx_eq, hy_eq, hz_eq]
      have hsum := nsfd_fraction_sum (x := x n) (y := y n) hch hden
      linarith
    exact hstep.trans ih

/-- Every solution of `IsExplicitNSFDSIRSol` with initial state `(x₀, y₀, z₀)` conserves the total
population `x n + y n + z n = x₀ + y₀ + z₀` for all `n : ℕ`. -/
theorem sum_eq_of_isExplicitNSFDSIRSol {b c h x₀ y₀ z₀ : ℝ} {x y z : ℕ → ℝ}
    (hsol : IsExplicitNSFDSIRSol b c h x y z)
    (hx0 : x 0 = x₀) (hy0 : y 0 = y₀) (hz0 : z 0 = z₀) (n : ℕ) :
    x n + y n + z n = x₀ + y₀ + z₀ := by
  rw [sum_eq_initial_of_isExplicitNSFDSIRSol hsol n, hx0, hy0, hz0]

/-- Expresses the removed compartment `z n` of an explicit NSFD SIR solution in terms of total
population and the susceptible and infected compartments. -/
theorem removed_eq_sub_of_isExplicitNSFDSIRSol {b c h x₀ y₀ z₀ : ℝ} {x y z : ℕ → ℝ}
    (hsol : IsExplicitNSFDSIRSol b c h x y z)
    (hx0 : x 0 = x₀) (hy0 : y 0 = y₀) (hz0 : z 0 = z₀) (n : ℕ) :
    z n = (x₀ + y₀ + z₀) - x n - y n := by
  have hsum := sum_eq_of_isExplicitNSFDSIRSol hsol hx0 hy0 hz0 n
  linarith

/-- All three compartments `(x n, y n, z n)` of an explicit NSFD SIR solution remain non-negative
for all `n : ℕ` when `b, c, h > 0`, `x 0 > 0`, `y 0 > 0`, and `z 0 ≥ 0`. -/
theorem nonneg_of_isExplicitNSFDSIRSol {b c h : ℝ} {x y z : ℕ → ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx0 : 0 < x 0) (hy0 : 0 < y 0) (hz0 : 0 ≤ z 0)
    (hsol : IsExplicitNSFDSIRSol b c h x y z) :
    ∀ n : ℕ, 0 ≤ x n ∧ 0 ≤ y n ∧ 0 ≤ z n := by
  have hpos := pos_susceptible_and_infected_of_isExplicitNSFDSIRSol hb hc hh hx0 hy0 hsol
  intro n
  refine ⟨(hpos n).1.le, (hpos n).2.le, ?_⟩
  induction n with
  | zero => exact hz0
  | succ n ih =>
    rcases hpos n with ⟨hxn, hyn⟩
    rw [hsol.removed_succ_eq n]
    have hbh : 0 < 1 + b * h := by positivity
    have hch : 0 < 1 + c * h := by positivity
    have hden : 0 < x n + y n * (1 + b * h) := by positivity
    positivity

/-- All three compartments `(x n, y n, z n)` of an implicit NSFD SIR solution remain non-negative
for all `n : ℕ` when `b, c, h > 0`, `x 0 > 0`, `y 0 > 0`, and `z 0 ≥ 0`. -/
theorem nonneg_of_isImplicitNSFDSIRSol {b c h : ℝ} {x y z : ℕ → ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx0 : 0 < x 0) (hy0 : 0 < y 0) (hz0 : 0 ≤ z 0)
    (hsol : IsImplicitNSFDSIRSol b c h x y z) :
    ∀ n : ℕ, 0 ≤ x n ∧ 0 ≤ y n ∧ 0 ≤ z n :=
  nonneg_of_isExplicitNSFDSIRSol hb hc hh hx0 hy0 hz0
    ((isImplicitNSFDSIRSol_iff_isExplicitNSFDSIRSol hb hc hh hx0 hy0).1 hsol)

/-- Non-negativity for all `n > 0` and conservation of total population `x n + y n + z n =
x₀ + y₀ + z₀` for all `n : ℕ` for any solution of the implicit NSFD SIR scheme under positive
parameters `b, c, h > 0` and admissible initial data `x₀ > 0`, `y₀ > 0`, `z₀ ≥ 0`. -/
theorem nonneg_and_sum_eq_of_isImplicitNSFDSIRSol {b c h x₀ y₀ z₀ : ℝ} {x y z : ℕ → ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h)
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hz₀ : 0 ≤ z₀)
    (hsol : IsImplicitNSFDSIRSol b c h x y z)
    (hx0 : x 0 = x₀) (hy0 : y 0 = y₀) (hz0 : z 0 = z₀) :
    (∀ n : ℕ, 0 < n → 0 ≤ x n ∧ 0 ≤ y n ∧ 0 ≤ z n) ∧
      (∀ n : ℕ, x n + y n + z n = x₀ + y₀ + z₀) := by
  have hnonneg := nonneg_of_isImplicitNSFDSIRSol hb hc hh
    (hx0.symm ▸ hx₀) (hy0.symm ▸ hy₀) (hz0.symm ▸ hz₀) hsol
  exact ⟨fun n _ ↦ hnonneg n, sum_eq_of_isImplicitNSFDSIRSol hsol hx0 hy0 hz0⟩

/-- Non-negativity for all `n > 0` and conservation of total population `x n + y n + z n =
x₀ + y₀ + z₀` for all `n : ℕ` for any solution of the explicit NSFD SIR scheme under positive
parameters `b, c, h > 0` and admissible initial data `x₀ > 0`, `y₀ > 0`, `z₀ ≥ 0`. -/
theorem nonneg_and_sum_eq_of_isExplicitNSFDSIRSol {b c h x₀ y₀ z₀ : ℝ} {x y z : ℕ → ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h)
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hz₀ : 0 ≤ z₀)
    (hsol : IsExplicitNSFDSIRSol b c h x y z)
    (hx0 : x 0 = x₀) (hy0 : y 0 = y₀) (hz0 : z 0 = z₀) :
    (∀ n : ℕ, 0 < n → 0 ≤ x n ∧ 0 ≤ y n ∧ 0 ≤ z n) ∧
      (∀ n : ℕ, x n + y n + z n = x₀ + y₀ + z₀) :=
  nonneg_and_sum_eq_of_isImplicitNSFDSIRSol hb hc hh hx₀ hy₀ hz₀
    ((isImplicitNSFDSIRSol_iff_isExplicitNSFDSIRSol hb hc hh
      (hx0.symm ▸ hx₀) (hy0.symm ▸ hy₀)).2 hsol)
    hx0 hy0 hz0

/-- The susceptible sequence `x` strictly decreases at each step of an explicit NSFD SIR solution
with `b, c, h > 0` and `x 0 > 0`, `y 0 > 0`. -/
theorem susceptible_succ_lt_of_isExplicitNSFDSIRSol {b c h : ℝ} {x y z : ℕ → ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx0 : 0 < x 0) (hy0 : 0 < y 0)
    (hsol : IsExplicitNSFDSIRSol b c h x y z) (n : ℕ) :
    x (n + 1) < x n := by
  rcases pos_susceptible_and_infected_of_isExplicitNSFDSIRSol hb hc hh hx0 hy0 hsol n with
    ⟨hxn, hyn⟩
  have hden : 0 < x n + y n * (1 + b * h) := by positivity
  have hprod : 0 < x n * (y n * (b * h)) := by positivity
  rw [hsol.susceptible_succ_eq n, div_lt_iff₀ hden]
  linarith

/-- The susceptible sequence `x` strictly decreases at each step of an implicit NSFD SIR solution
with `b, c, h > 0` and `x 0 > 0`, `y 0 > 0`. -/
theorem susceptible_succ_lt_of_isImplicitNSFDSIRSol {b c h : ℝ} {x y z : ℕ → ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx0 : 0 < x 0) (hy0 : 0 < y 0)
    (hsol : IsImplicitNSFDSIRSol b c h x y z) (n : ℕ) :
    x (n + 1) < x n :=
  susceptible_succ_lt_of_isExplicitNSFDSIRSol hb hc hh hx0 hy0
    ((isImplicitNSFDSIRSol_iff_isExplicitNSFDSIRSol hb hc hh hx0 hy0).1 hsol) n

/-- Strict antitone property of the susceptible trajectory `x` for an explicit NSFD SIR solution. -/
theorem strictAnti_susceptible_of_isExplicitNSFDSIRSol {b c h : ℝ} {x y z : ℕ → ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx0 : 0 < x 0) (hy0 : 0 < y 0)
    (hsol : IsExplicitNSFDSIRSol b c h x y z) :
    StrictAnti x :=
  strictAnti_nat_of_succ_lt
    (susceptible_succ_lt_of_isExplicitNSFDSIRSol hb hc hh hx0 hy0 hsol)

/-- Strict antitone property of the susceptible trajectory `x` for an implicit NSFD SIR solution. -/
theorem strictAnti_susceptible_of_isImplicitNSFDSIRSol {b c h : ℝ} {x y z : ℕ → ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx0 : 0 < x 0) (hy0 : 0 < y 0)
    (hsol : IsImplicitNSFDSIRSol b c h x y z) :
    StrictAnti x :=
  strictAnti_nat_of_succ_lt
    (susceptible_succ_lt_of_isImplicitNSFDSIRSol hb hc hh hx0 hy0 hsol)

/-- The removed sequence `z` strictly increases at each step of an implicit NSFD SIR solution with
`b, c, h > 0` and `x 0 > 0`, `y 0 > 0`. -/
theorem removed_lt_succ_of_isImplicitNSFDSIRSol {b c h : ℝ} {x y z : ℕ → ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx0 : 0 < x 0) (hy0 : 0 < y 0)
    (hsol : IsImplicitNSFDSIRSol b c h x y z) (n : ℕ) :
    z n < z (n + 1) := by
  have hy1 : 0 < y (n + 1) :=
    (pos_susceptible_and_infected_of_isImplicitNSFDSIRSol hb hc hh hx0 hy0 hsol (n + 1)).2
  have hdiff := hsol.removed_diff_eq n
  have hpos : 0 < (z (n + 1) - z n) / h := by
    rw [hdiff]
    positivity
  have hsub : 0 < z (n + 1) - z n := (div_pos_iff_of_pos_right hh).1 hpos
  linarith

/-- The removed sequence `z` strictly increases at each step of an explicit NSFD SIR solution with
`b, c, h > 0` and `x 0 > 0`, `y 0 > 0`. -/
theorem removed_lt_succ_of_isExplicitNSFDSIRSol {b c h : ℝ} {x y z : ℕ → ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx0 : 0 < x 0) (hy0 : 0 < y 0)
    (hsol : IsExplicitNSFDSIRSol b c h x y z) (n : ℕ) :
    z n < z (n + 1) :=
  removed_lt_succ_of_isImplicitNSFDSIRSol hb hc hh hx0 hy0
    ((isImplicitNSFDSIRSol_iff_isExplicitNSFDSIRSol hb hc hh hx0 hy0).2 hsol) n

/-- Strict monotonicity of the removed trajectory `z` for an implicit NSFD SIR solution. -/
theorem strictMono_removed_of_isImplicitNSFDSIRSol {b c h : ℝ} {x y z : ℕ → ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx0 : 0 < x 0) (hy0 : 0 < y 0)
    (hsol : IsImplicitNSFDSIRSol b c h x y z) :
    StrictMono z :=
  strictMono_nat_of_lt_succ
    (removed_lt_succ_of_isImplicitNSFDSIRSol hb hc hh hx0 hy0 hsol)

/-- Strict monotonicity of the removed trajectory `z` for an explicit NSFD SIR solution. -/
theorem strictMono_removed_of_isExplicitNSFDSIRSol {b c h : ℝ} {x y z : ℕ → ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx0 : 0 < x 0) (hy0 : 0 < y 0)
    (hsol : IsExplicitNSFDSIRSol b c h x y z) :
    StrictMono z :=
  strictMono_nat_of_lt_succ
    (removed_lt_succ_of_isExplicitNSFDSIRSol hb hc hh hx0 hy0 hsol)

/-- Uniform upper bound by total population `N = x₀ + y₀ + z₀` on all compartments of an implicit
NSFD SIR solution with `b, c, h > 0` and `x₀ > 0`, `y₀ > 0`, `z₀ ≥ 0`. -/
theorem bounded_of_isImplicitNSFDSIRSol {b c h x₀ y₀ z₀ : ℝ} {x y z : ℕ → ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h)
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hz₀ : 0 ≤ z₀)
    (hsol : IsImplicitNSFDSIRSol b c h x y z)
    (hx0 : x 0 = x₀) (hy0 : y 0 = y₀) (hz0 : z 0 = z₀) :
    ∀ n : ℕ, x n ≤ x₀ + y₀ + z₀ ∧ y n ≤ x₀ + y₀ + z₀ ∧ z n ≤ x₀ + y₀ + z₀ := by
  intro n
  rcases nonneg_of_isImplicitNSFDSIRSol hb hc hh
    (hx0.symm ▸ hx₀) (hy0.symm ▸ hy₀) (hz0.symm ▸ hz₀) hsol n with ⟨hxn, hyn, hzn⟩
  have hsum := sum_eq_of_isImplicitNSFDSIRSol hsol hx0 hy0 hz0 n
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Uniform upper bound by total population `N = x₀ + y₀ + z₀` on all compartments of an explicit
NSFD SIR solution with `b, c, h > 0` and `x₀ > 0`, `y₀ > 0`, `z₀ ≥ 0`. -/
theorem bounded_of_isExplicitNSFDSIRSol {b c h x₀ y₀ z₀ : ℝ} {x y z : ℕ → ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h)
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hz₀ : 0 ≤ z₀)
    (hsol : IsExplicitNSFDSIRSol b c h x y z)
    (hx0 : x 0 = x₀) (hy0 : y 0 = y₀) (hz0 : z 0 = z₀) :
    ∀ n : ℕ, x n ≤ x₀ + y₀ + z₀ ∧ y n ≤ x₀ + y₀ + z₀ ∧ z n ≤ x₀ + y₀ + z₀ :=
  bounded_of_isImplicitNSFDSIRSol hb hc hh hx₀ hy₀ hz₀
    ((isImplicitNSFDSIRSol_iff_isExplicitNSFDSIRSol hb hc hh
      (hx0.symm ▸ hx₀) (hy0.symm ▸ hy₀)).2 hsol)
    hx0 hy0 hz0

/-! ### Subsection 3.2: Continuity and Equilibrium Points of `nsfdStep` -/

@[simp, grind =]
theorem nsfdStep_equilibrium (b c h α z : ℝ) :
    nsfdStep b c h (α, 0, z) = (α, 0, z) := by
  by_cases hα : α = 0
  · subst hα
    simp [nsfdStep]
  · ext <;> simp [nsfdStep, hα]

/-- Componentwise upper bounds for `nsfdStep b c h p` on `{p | 0 ≤ p.1 ∧ 0 ≤ p.2.1}` used to
establish continuity at `(0, 0, z)`. -/
private lemma nsfdStep_le_coords {b c h : ℝ} {p : ℝ × ℝ × ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hh : 0 ≤ h) (hx : 0 ≤ p.1) (hy : 0 ≤ p.2.1) :
    0 ≤ (nsfdStep b c h p).1 ∧ (nsfdStep b c h p).1 ≤ p.1 ∧
      0 ≤ (nsfdStep b c h p).2.1 ∧
        (nsfdStep b c h p).2.1 ≤ p.2.1 * (1 + b * h) / (1 + c * h) := by
  have hch : 0 < 1 + c * h := by positivity
  rcases eq_or_lt_of_le (add_nonneg hx hy) with hzero | hpos
  · have hx0 : p.1 = 0 := by linarith
    have hy0 : p.2.1 = 0 := by linarith
    simp [nsfdStep, hx0, hy0]
  · have hybh : 0 ≤ p.2.1 * (b * h) := by positivity
    have hden : 0 < p.1 + p.2.1 * (1 + b * h) := by linarith
    have hfst_nonneg : 0 ≤ (nsfdStep b c h p).1 := by
      simp only [nsfdStep_fst]; positivity
    have hfst_le : (nsfdStep b c h p).1 ≤ p.1 := by
      simp only [nsfdStep_fst]
      rw [div_le_iff₀ hden]
      have hterm : 0 ≤ p.1 * (p.2.1 * (b * h)) := by positivity
      linarith
    have hsnd_nonneg : 0 ≤ (nsfdStep b c h p).2.1 := by
      simp only [nsfdStep_snd_fst]; positivity
    have hsnd_le : (nsfdStep b c h p).2.1 ≤ p.2.1 * (1 + b * h) / (1 + c * h) := by
      simp only [nsfdStep_snd_fst]
      rw [div_le_div_iff₀ (mul_pos hch hden) hch]
      have hdiff : 0 ≤ p.2.1 * (1 + b * h) * (1 + c * h) * (p.2.1 * (b * h)) := by positivity
      linarith
    exact ⟨hfst_nonneg, hfst_le, hsnd_nonneg, hsnd_le⟩

/-- For non-negative parameters `b, c, h ≥ 0`, the evolution map `nsfdStep b c h` is continuous on
`{p : ℝ × ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2.1}`, extending its rational expression continuously across the
singular line `p.1 = 0`, `p.2.1 = 0` via `nsfdStep b c h (0, 0, z) = (0, 0, z)`. -/
theorem continuousOn_nsfdStep {b c h : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hh : 0 ≤ h) :
    ContinuousOn (nsfdStep b c h) {p : ℝ × ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2.1} := by
  let S : Set (ℝ × ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2.1}
  have hch : 0 < 1 + c * h := by positivity
  have hfst : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ (nsfdStep b c h p).1) S := by
    intro p₀ hp₀
    rcases eq_or_lt_of_le (add_nonneg hp₀.1 hp₀.2) with hzero | hpos
    · have hx0 : p₀.1 = 0 := by linarith [hp₀.1, hp₀.2]
      have hy0 : p₀.2.1 = 0 := by linarith [hp₀.1, hp₀.2]
      have hval : (nsfdStep b c h p₀).1 = 0 := by simp [nsfdStep, hx0, hy0]
      rw [ContinuousWithinAt, hval]
      have hupper : Filter.Tendsto Prod.fst (nhdsWithin p₀ S) (nhds 0) := by
        have hcont : Filter.Tendsto Prod.fst (nhdsWithin p₀ S) (nhds p₀.1) :=
          continuous_fst.continuousWithinAt
        rwa [hx0] at hcont
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
      · exact Filter.eventually_of_mem self_mem_nhdsWithin fun p hp ↦
          (nsfdStep_le_coords hb hc hh hp.1 hp.2).1
      · exact Filter.eventually_of_mem self_mem_nhdsWithin fun p hp ↦
          (nsfdStep_le_coords hb hc hh hp.1 hp.2).2.1
    · have hybh : 0 ≤ p₀.2.1 * (b * h) := by have := hp₀.2; positivity
      have hden : p₀.1 + p₀.2.1 * (1 + b * h) ≠ 0 := by linarith [hp₀.1, hp₀.2]
      have hcont : ContinuousAt
          (fun p : ℝ × ℝ × ℝ ↦ p.1 * (p.1 + p.2.1) / (p.1 + p.2.1 * (1 + b * h))) p₀ := by
        fun_prop (disch := assumption)
      exact hcont.continuousWithinAt
  have hsnd : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ (nsfdStep b c h p).2.1) S := by
    intro p₀ hp₀
    rcases eq_or_lt_of_le (add_nonneg hp₀.1 hp₀.2) with hzero | hpos
    · have hx0 : p₀.1 = 0 := by linarith [hp₀.1, hp₀.2]
      have hy0 : p₀.2.1 = 0 := by linarith [hp₀.1, hp₀.2]
      have hval : (nsfdStep b c h p₀).2.1 = 0 := by simp [nsfdStep, hx0, hy0]
      rw [ContinuousWithinAt, hval]
      have hupper : Filter.Tendsto
          (fun p : ℝ × ℝ × ℝ ↦ p.2.1 * (1 + b * h) / (1 + c * h))
          (nhdsWithin p₀ S) (nhds 0) := by
        have hlin : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.2.1 * (1 + b * h) / (1 + c * h)) := by
          fun_prop
        have hcont : Filter.Tendsto
            (fun p : ℝ × ℝ × ℝ ↦ p.2.1 * (1 + b * h) / (1 + c * h))
            (nhdsWithin p₀ S) (nhds (p₀.2.1 * (1 + b * h) / (1 + c * h))) :=
          hlin.continuousWithinAt
        have hz : p₀.2.1 * (1 + b * h) / (1 + c * h) = 0 := by rw [hy0]; ring
        rwa [hz] at hcont
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
      · exact Filter.eventually_of_mem self_mem_nhdsWithin fun p hp ↦
          (nsfdStep_le_coords hb hc hh hp.1 hp.2).2.2.1
      · exact Filter.eventually_of_mem self_mem_nhdsWithin fun p hp ↦
          (nsfdStep_le_coords hb hc hh hp.1 hp.2).2.2.2
    · have hybh : 0 ≤ p₀.2.1 * (b * h) := by have := hp₀.2; positivity
      have hden : (1 + c * h) * (p₀.1 + p₀.2.1 * (1 + b * h)) ≠ 0 :=
        mul_ne_zero hch.ne' (by linarith [hp₀.1, hp₀.2])
      have hcont : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦
          p.2.1 * (1 + b * h) * (p.1 + p.2.1) /
            ((1 + c * h) * (p.1 + p.2.1 * (1 + b * h)))) p₀ := by
        fun_prop (disch := assumption)
      exact hcont.continuousWithinAt
  have htrd : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ (nsfdStep b c h p).2.2) S := by
    have heq : (fun p : ℝ × ℝ × ℝ ↦ (nsfdStep b c h p).2.2) =
        fun p ↦ c * h * (nsfdStep b c h p).2.1 + p.2.2 := by
      ext p
      exact nsfdStep_snd_snd_eq_add b c h p
    rw [heq]
    exact (continuousOn_const.mul hsnd).add (continuous_snd.comp continuous_snd).continuousOn
  exact hfst.prodMk (hsnd.prodMk htrd)

/-- As `p` approaches `(0, 0, z)` from `{p | 0 < p.1 ∧ 0 < p.2.1}`, `nsfdStep b c h p` converges
to `(0, 0, z)`, confirming that `(0, 0, z)` is the continuous extension of the rational map. -/
theorem tendsto_nsfdStep_zero_zero {b c h : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hh : 0 ≤ h) (z : ℝ) :
    Filter.Tendsto (nsfdStep b c h)
      (nhdsWithin (0, 0, z) {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.1})
      (nhds (0, 0, z)) := by
  have hcont : ContinuousWithinAt (nsfdStep b c h)
      {p : ℝ × ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2.1} (0, 0, z) :=
    continuousOn_nsfdStep hb hc hh (0, 0, z) ⟨le_rfl, le_rfl⟩
  rw [ContinuousWithinAt, nsfdStep_equilibrium] at hcont
  exact hcont.mono_left (nhdsWithin_mono _ fun _ hp ↦ ⟨hp.1.le, hp.2.le⟩)

/-- On `{p | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 < p.1 + p.2.1}` with total population
`p.1 + p.2.1 + p.2.2 = N` and `b, c, h > 0`, the fixed points of `nsfdStep b c h` are precisely
`(α, 0, N - α)` with `α > 0`. -/
theorem nsfdStep_eq_self_iff_of_pos_sum {b c h N : ℝ} {p : ℝ × ℝ × ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h)
    (hx : 0 ≤ p.1) (hy : 0 ≤ p.2.1) (hxy : 0 < p.1 + p.2.1) (hN : p.1 + p.2.1 + p.2.2 = N) :
    nsfdStep b c h p = p ↔ ∃ α > 0, p = (α, 0, N - α) := by
  constructor
  · intro hfix
    have htrd : (nsfdStep b c h p).2.2 = p.2.2 := congrArg (fun q ↦ q.2.2) hfix
    rw [nsfdStep_snd_snd] at htrd
    have hbh : 0 < 1 + b * h := add_pos zero_lt_one (mul_pos hb hh)
    have hch : 0 < 1 + c * h := add_pos zero_lt_one (mul_pos hc hh)
    have hybh : 0 ≤ p.2.1 * (b * h) := by positivity
    have hden : 0 < p.1 + p.2.1 * (1 + b * h) := by linarith
    have hfrac : c * h * p.2.1 * (1 + b * h) * (p.1 + p.2.1) /
        ((1 + c * h) * (p.1 + p.2.1 * (1 + b * h))) = 0 := by linarith
    have hnum : c * h * p.2.1 * (1 + b * h) * (p.1 + p.2.1) = 0 :=
      (div_eq_zero_iff.1 hfrac).resolve_right (mul_ne_zero hch.ne' hden.ne')
    have hy0 : p.2.1 = 0 := by
      have hc_ne : c ≠ 0 := hc.ne'
      have hh_ne : h ≠ 0 := hh.ne'
      have hbh_ne : 1 + b * h ≠ 0 := hbh.ne'
      have hxy_ne : p.1 + p.2.1 ≠ 0 := hxy.ne'
      rcases mul_eq_zero.1 hnum with h1 | h2
      · rcases mul_eq_zero.1 h1 with h3 | h4
        · rcases mul_eq_zero.1 h3 with h5 | hy_zero
          · exact False.elim ((mul_ne_zero hc_ne hh_ne) h5)
          · exact hy_zero
        · exact False.elim (hbh_ne h4)
      · exact False.elim (hxy_ne h2)
    refine ⟨p.1, by linarith, ?_⟩
    rcases p with ⟨x, y, z⟩
    simp only at hy0 hN
    ext <;> simp [hy0]; linarith
  · rintro ⟨α, _, rfl⟩
    exact nsfdStep_equilibrium b c h α (N - α)

/-- On `{p | 0 ≤ p.1 ∧ 0 ≤ p.2.1}` with total population `p.1 + p.2.1 + p.2.2 = N` and
`b, c, h > 0`, the fixed points of `nsfdStep b c h` are precisely `(α, 0, N - α)` with `α ≥ 0`. -/
theorem nsfdStep_eq_self_iff {b c h N : ℝ} {p : ℝ × ℝ × ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h)
    (hx : 0 ≤ p.1) (hy : 0 ≤ p.2.1) (hN : p.1 + p.2.1 + p.2.2 = N) :
    nsfdStep b c h p = p ↔ ∃ α ≥ 0, p = (α, 0, N - α) := by
  rcases eq_or_lt_of_le (add_nonneg hx hy) with hzero | hpos
  · have hx0 : p.1 = 0 := by linarith
    have hy0 : p.2.1 = 0 := by linarith
    have hp : p = (0, 0, N) := by
      rcases p with ⟨x, y, z⟩
      simp only at hx0 hy0 hN
      ext <;> simp [hx0, hy0]; linarith
    rw [hp, nsfdStep_equilibrium]
    refine ⟨fun _ ↦ ⟨0, le_rfl, by simp⟩, fun _ ↦ rfl⟩
  · rw [nsfdStep_eq_self_iff_of_pos_sum hb hc hh hx hy hpos hN]
    constructor
    · rintro ⟨α, hα, rfl⟩
      exact ⟨α, hα.le, rfl⟩
    · rintro ⟨α, _, hp⟩
      have hxα : p.1 = α := congrArg Prod.fst hp
      have hy0 : p.2.1 = 0 := congrArg (fun q ↦ q.2.1) hp
      exact ⟨α, by linarith, hp⟩

/-- On the non-negative population simplex `0 ≤ p.1`, `0 ≤ p.2.1`, `0 ≤ p.2.2`,
`p.1 + p.2.1 + p.2.2 = N` with `b, c, h > 0`, the fixed points of `nsfdStep b c h` are precisely
`(α, 0, N - α)` with `α ∈ Set.Icc 0 N`. -/
theorem nsfdStep_eq_self_iff_mem_Icc {b c h N : ℝ} {p : ℝ × ℝ × ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h)
    (hx : 0 ≤ p.1) (hy : 0 ≤ p.2.1) (hz : 0 ≤ p.2.2) (hN : p.1 + p.2.1 + p.2.2 = N) :
    nsfdStep b c h p = p ↔ ∃ α ∈ Set.Icc 0 N, p = (α, 0, N - α) := by
  rw [nsfdStep_eq_self_iff hb hc hh hx hy hN]
  constructor
  · rintro ⟨α, hα, hp⟩
    have hzα : p.2.2 = N - α := congrArg (fun q ↦ q.2.2) hp
    exact ⟨α, ⟨hα, by linarith⟩, hp⟩
  · rintro ⟨α, hα, hp⟩
    exact ⟨α, hα.1, hp⟩

/-! ### Subsection 3.3: Closed-Form Exact Solution -/

/-- Initial susceptible-to-infected ratio `κ̄ = x₀ / y₀`. -/
noncomputable def susceptibleRatio (x₀ y₀ : ℝ) : ℝ :=
  x₀ / y₀

/-- Definitional unfolding of `susceptibleRatio`. -/
theorem susceptibleRatio_def (x₀ y₀ : ℝ) :
    susceptibleRatio x₀ y₀ = x₀ / y₀ :=
  rfl

/-- Step-rate ratio `ξ = (1 + c * h) / (1 + b * h)` governing geometric scaling of `x n / y n`. -/
noncomputable def stepRateRatio (b c h : ℝ) : ℝ :=
  (1 + c * h) / (1 + b * h)

/-- Definitional unfolding of `stepRateRatio`. -/
theorem stepRateRatio_def (b c h : ℝ) :
    stepRateRatio b c h = (1 + c * h) / (1 + b * h) :=
  rfl

/-- Exact closed-form susceptible trajectory
`x_n = x₀ * ∏ i ∈ Finset.Icc 1 n, (1 + κ̄ * ξ^(i - 1)) / (1 + b * h + κ̄ * ξ^(i - 1))`. -/
noncomputable def exactSusceptible (b c h x₀ y₀ : ℝ) (n : ℕ) : ℝ :=
  x₀ * ∏ i ∈ Finset.Icc 1 n,
    (1 + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ (i - 1)) /
      (1 + b * h + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ (i - 1))

/-- Definitional unfolding of `exactSusceptible`. -/
theorem exactSusceptible_def (b c h x₀ y₀ : ℝ) (n : ℕ) :
    exactSusceptible b c h x₀ y₀ n =
      x₀ * ∏ i ∈ Finset.Icc 1 n,
        (1 + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ (i - 1)) /
          (1 + b * h + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ (i - 1)) :=
  rfl

/-- Exact closed-form infected trajectory
`y_n = (y₀ / ξ^n) * ∏ i ∈ Finset.Icc 1 n, (1 + κ̄ * ξ^(i - 1)) / (1 + b * h + κ̄ * ξ^(i - 1))`. -/
noncomputable def exactInfected (b c h x₀ y₀ : ℝ) (n : ℕ) : ℝ :=
  y₀ / stepRateRatio b c h ^ n * ∏ i ∈ Finset.Icc 1 n,
    (1 + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ (i - 1)) /
      (1 + b * h + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ (i - 1))

/-- Definitional unfolding of `exactInfected`. -/
theorem exactInfected_def (b c h x₀ y₀ : ℝ) (n : ℕ) :
    exactInfected b c h x₀ y₀ n =
      y₀ / stepRateRatio b c h ^ n * ∏ i ∈ Finset.Icc 1 n,
        (1 + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ (i - 1)) /
          (1 + b * h + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ (i - 1)) :=
  rfl

/-- Exact closed-form removed trajectory
`z_n = (x₀ + y₀ + z₀) - (x₀ + y₀ / ξ^n) * ∏ i ∈ Finset.Icc 1 n, ...`. -/
noncomputable def exactRemoved (b c h x₀ y₀ z₀ : ℝ) (n : ℕ) : ℝ :=
  (x₀ + y₀ + z₀) - (x₀ + y₀ / stepRateRatio b c h ^ n) * ∏ i ∈ Finset.Icc 1 n,
    (1 + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ (i - 1)) /
      (1 + b * h + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ (i - 1))

/-- Definitional unfolding of `exactRemoved`. -/
theorem exactRemoved_def (b c h x₀ y₀ z₀ : ℝ) (n : ℕ) :
    exactRemoved b c h x₀ y₀ z₀ n =
      (x₀ + y₀ + z₀) - (x₀ + y₀ / stepRateRatio b c h ^ n) * ∏ i ∈ Finset.Icc 1 n,
        (1 + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ (i - 1)) /
          (1 + b * h + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ (i - 1)) :=
  rfl

/-- Positivity of `susceptibleRatio x₀ y₀` for `x₀ > 0` and `y₀ > 0`. -/
theorem susceptibleRatio_pos {x₀ y₀ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) :
    0 < susceptibleRatio x₀ y₀ :=
  div_pos hx₀ hy₀

/-- Non-negativity of `susceptibleRatio x₀ y₀` for `x₀ ≥ 0` and `y₀ ≥ 0`. -/
theorem susceptibleRatio_nonneg {x₀ y₀ : ℝ} (hx₀ : 0 ≤ x₀) (hy₀ : 0 ≤ y₀) :
    0 ≤ susceptibleRatio x₀ y₀ :=
  div_nonneg hx₀ hy₀

/-- Cancellation identity `susceptibleRatio x₀ y₀ * y₀ = x₀` when `y₀ ≠ 0`. -/
theorem susceptibleRatio_mul_cancel {x₀ y₀ : ℝ} (hy₀ : y₀ ≠ 0) :
    susceptibleRatio x₀ y₀ * y₀ = x₀ :=
  div_mul_cancel₀ x₀ hy₀

/-- Positivity of `stepRateRatio b c h` for `b, c, h > 0`. -/
theorem stepRateRatio_pos {b c h : ℝ} (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) :
    0 < stepRateRatio b c h :=
  div_pos (add_pos zero_lt_one (mul_pos hc hh)) (add_pos zero_lt_one (mul_pos hb hh))

/-- Non-vanishing of `stepRateRatio b c h` for `b, c, h > 0`. -/
theorem stepRateRatio_ne_zero {b c h : ℝ} (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) :
    stepRateRatio b c h ≠ 0 :=
  (stepRateRatio_pos hb hc hh).ne'

/-- Clearing the denominator of `stepRateRatio b c h` when `1 + b * h ≠ 0`. -/
theorem stepRateRatio_mul_one_add {b c h : ℝ} (hbh : 1 + b * h ≠ 0) :
    stepRateRatio b c h * (1 + b * h) = 1 + c * h :=
  div_mul_cancel₀ (1 + c * h) hbh

/-- Formula for `1 - stepRateRatio b c h` when `1 + b * h ≠ 0`. -/
theorem one_sub_stepRateRatio {b c h : ℝ} (hbh : 1 + b * h ≠ 0) :
    1 - stepRateRatio b c h = (b - c) * h / (1 + b * h) := by
  rw [stepRateRatio_def, one_sub_div hbh]
  ring_nf

/-- For `b > 0` and `h > 0`, `stepRateRatio b c h = 1` holds if and only if `c = b`. -/
theorem stepRateRatio_eq_one_iff {b c h : ℝ} (hb : 0 < b) (hh : 0 < h) :
    stepRateRatio b c h = 1 ↔ c = b := by
  have hbh : 0 < 1 + b * h := add_pos zero_lt_one (mul_pos hb hh)
  rw [stepRateRatio_def, div_eq_one_iff_eq hbh.ne']
  constructor <;> intro hcb
  · exact mul_right_cancel₀ hh.ne' (by linarith)
  · rw [hcb]

/-- At equal transmission and recovery rates (`c = b`), `stepRateRatio b b h = 1` whenever
`1 + b * h ≠ 0`. -/
theorem stepRateRatio_self {b h : ℝ} (hbh : 1 + b * h ≠ 0) :
    stepRateRatio b b h = 1 :=
  div_self hbh

/-- For `b > 0` and `h > 0`, `stepRateRatio b c h < 1` holds if and only if `c < b`. -/
theorem stepRateRatio_lt_one_iff {b c h : ℝ} (hb : 0 < b) (hh : 0 < h) :
    stepRateRatio b c h < 1 ↔ c < b := by
  have hbh : 0 < 1 + b * h := add_pos zero_lt_one (mul_pos hb hh)
  rw [stepRateRatio_def, div_lt_one hbh]
  exact ⟨fun hlt ↦ (mul_lt_mul_iff_left₀ hh).1 (by linarith),
    fun hlt ↦ by linarith [mul_lt_mul_of_pos_right hlt hh]⟩

/-- For `b > 0` and `h > 0`, `1 < stepRateRatio b c h` holds if and only if `b < c`. -/
theorem one_lt_stepRateRatio_iff {b c h : ℝ} (hb : 0 < b) (hh : 0 < h) :
    1 < stepRateRatio b c h ↔ b < c := by
  have hbh : 0 < 1 + b * h := add_pos zero_lt_one (mul_pos hb hh)
  rw [stepRateRatio_def, one_lt_div hbh]
  exact ⟨fun hlt ↦ (mul_lt_mul_iff_left₀ hh).1 (by linarith),
    fun hlt ↦ by linarith [mul_lt_mul_of_pos_right hlt hh]⟩

/-- For `b > 0` and `h > 0`, `stepRateRatio b c h ≤ 1` holds if and only if `c ≤ b`. -/
theorem stepRateRatio_le_one_iff {b c h : ℝ} (hb : 0 < b) (hh : 0 < h) :
    stepRateRatio b c h ≤ 1 ↔ c ≤ b := by
  have hbh : 0 < 1 + b * h := add_pos zero_lt_one (mul_pos hb hh)
  rw [stepRateRatio_def, div_le_one hbh]
  exact ⟨fun hle ↦ le_of_mul_le_mul_right (by linarith) hh,
    fun hle ↦ by linarith [mul_le_mul_of_nonneg_right hle hh.le]⟩

/-- For `b > 0` and `h > 0`, `1 ≤ stepRateRatio b c h` holds if and only if `b ≤ c`. -/
theorem one_le_stepRateRatio_iff {b c h : ℝ} (hb : 0 < b) (hh : 0 < h) :
    1 ≤ stepRateRatio b c h ↔ b ≤ c := by
  have hbh : 0 < 1 + b * h := add_pos zero_lt_one (mul_pos hb hh)
  rw [stepRateRatio_def, one_le_div hbh]
  exact ⟨fun hle ↦ le_of_mul_le_mul_right (by linarith) hh,
    fun hle ↦ by linarith [mul_le_mul_of_nonneg_right hle hh.le]⟩

@[simp, grind =]
theorem exactSusceptible_zero (b c h x₀ y₀ : ℝ) :
    exactSusceptible b c h x₀ y₀ 0 = x₀ := by
  simp [exactSusceptible]

@[simp, grind =]
theorem exactInfected_zero (b c h x₀ y₀ : ℝ) :
    exactInfected b c h x₀ y₀ 0 = y₀ := by
  simp [exactInfected]

@[simp, grind =]
theorem exactRemoved_zero (b c h x₀ y₀ z₀ : ℝ) :
    exactRemoved b c h x₀ y₀ z₀ 0 = z₀ := by
  simp [exactRemoved]

/-- Re-indexing identity shifting a product over `Finset.Icc 1 n` to `Finset.range n`. -/
private lemma prod_Icc_one_sub_one (g : ℕ → ℝ) (n : ℕ) :
    (∏ i ∈ Finset.Icc 1 n, g (i - 1)) = ∏ k ∈ Finset.range n, g k := by
  rw [← Finset.Ico_add_one_right_eq_Icc]
  have h1 : Finset.Ico 1 (n + 1) = Finset.Ico 1 (1 + n) := by rw [Nat.add_comm]
  rw [h1, Finset.prod_Ico_eq_prod_range]
  simp

/-- Rewrites `exactSusceptible b c h x₀ y₀ n` as a `0`-indexed product over `Finset.range n`. -/
theorem exactSusceptible_eq_prod_range (b c h x₀ y₀ : ℝ) (n : ℕ) :
    exactSusceptible b c h x₀ y₀ n =
      x₀ * ∏ k ∈ Finset.range n,
        (1 + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ k) /
          (1 + b * h + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ k) := by
  rw [exactSusceptible_def, prod_Icc_one_sub_one
    (fun k ↦ (1 + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ k) /
      (1 + b * h + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ k)) n]

/-- Rewrites `exactInfected b c h x₀ y₀ n` using a `0`-indexed product over `Finset.range n`. -/
theorem exactInfected_eq_prod_range (b c h x₀ y₀ : ℝ) (n : ℕ) :
    exactInfected b c h x₀ y₀ n =
      y₀ / stepRateRatio b c h ^ n * ∏ k ∈ Finset.range n,
        (1 + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ k) /
          (1 + b * h + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ k) := by
  rw [exactInfected_def, prod_Icc_one_sub_one
    (fun k ↦ (1 + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ k) /
      (1 + b * h + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ k)) n]

/-- Absorbs `stepRateRatio b c h ^ n` into the `Finset.range n` product for `exactInfected`. -/
theorem exactInfected_eq_mul_prod_range (b c h x₀ y₀ : ℝ) (n : ℕ) :
    exactInfected b c h x₀ y₀ n =
      y₀ * ∏ k ∈ Finset.range n,
        (1 + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ k) /
          (stepRateRatio b c h *
            (1 + b * h + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ k)) := by
  rw [exactInfected_eq_prod_range]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, pow_succ]
    have hstep : y₀ / (stepRateRatio b c h ^ n * stepRateRatio b c h) *
        ((∏ x ∈ Finset.range n,
            (1 + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ x) /
              (1 + b * h + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ x)) *
          ((1 + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ n) /
            (1 + b * h + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ n))) =
        (y₀ / stepRateRatio b c h ^ n * ∏ x ∈ Finset.range n,
            (1 + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ x) /
              (1 + b * h + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ x)) *
          ((1 + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ n) /
            (stepRateRatio b c h *
              (1 + b * h + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ n))) := by
      simp only [div_eq_mul_inv, mul_inv]
      ring
    rw [hstep, ih, mul_assoc]

/-- Reciprocal-sum product representation of `exactSusceptible` for positive parameters and initial
susceptible and infected counts. -/
theorem exactSusceptible_eq_prod_inv_one_add {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (n : ℕ) :
    exactSusceptible b c h x₀ y₀ n =
      x₀ * ∏ k ∈ Finset.range n,
        1 / (1 + b * h / (1 + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ k)) := by
  rw [exactSusceptible_eq_prod_range]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hκ : 0 < susceptibleRatio x₀ y₀ := susceptibleRatio_pos hx₀ hy₀
  have hξ : 0 < stepRateRatio b c h := stepRateRatio_pos hb hc hh
  have hnum : 0 < 1 + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ k := by positivity
  have hden : 0 < 1 + b * h + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ k := by positivity
  field_simp [hnum.ne', hden.ne']
  ring

/-- Reciprocal-sum product representation of `exactInfected` for positive parameters and initial
susceptible and infected counts. -/
theorem exactInfected_eq_prod_inv_add {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (n : ℕ) :
    exactInfected b c h x₀ y₀ n =
      y₀ * ∏ k ∈ Finset.range n,
        1 / (stepRateRatio b c h +
          b * h * stepRateRatio b c h /
            (1 + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ k)) := by
  rw [exactInfected_eq_mul_prod_range]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hκ : 0 < susceptibleRatio x₀ y₀ := susceptibleRatio_pos hx₀ hy₀
  have hξ : 0 < stepRateRatio b c h := stepRateRatio_pos hb hc hh
  have hnum : 0 < 1 + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ k := by positivity
  have hden : 0 < 1 + b * h + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ k := by positivity
  field_simp [hnum.ne', hden.ne', hξ.ne']
  ring

/-- Expresses `exactRemoved` directly as total population minus `exactSusceptible` and
`exactInfected`. -/
theorem exactRemoved_eq_sub (b c h x₀ y₀ z₀ : ℝ) (n : ℕ) :
    exactRemoved b c h x₀ y₀ z₀ n =
      (x₀ + y₀ + z₀) - exactSusceptible b c h x₀ y₀ n - exactInfected b c h x₀ y₀ n := by
  rw [exactRemoved_def, exactSusceptible_def, exactInfected_def]
  ring

/-- The three exact closed-form sequences sum identically to `x₀ + y₀ + z₀` for every `n : ℕ`. -/
theorem exactSusceptible_add_exactInfected_add_exactRemoved (b c h x₀ y₀ z₀ : ℝ) (n : ℕ) :
    exactSusceptible b c h x₀ y₀ n + exactInfected b c h x₀ y₀ n +
      exactRemoved b c h x₀ y₀ z₀ n = x₀ + y₀ + z₀ := by
  rw [exactRemoved_eq_sub]
  ring

/-- Multiplicative step identity for `exactSusceptible` at `n + 1`. -/
theorem exactSusceptible_succ (b c h x₀ y₀ : ℝ) (n : ℕ) :
    exactSusceptible b c h x₀ y₀ (n + 1) =
      exactSusceptible b c h x₀ y₀ n *
        ((1 + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ n) /
          (1 + b * h + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ n)) := by
  rw [exactSusceptible_eq_prod_range, exactSusceptible_eq_prod_range, Finset.prod_range_succ,
    mul_assoc]

/-- Multiplicative step identity for `exactInfected` at `n + 1`. -/
theorem exactInfected_succ (b c h x₀ y₀ : ℝ) (n : ℕ) :
    exactInfected b c h x₀ y₀ (n + 1) =
      exactInfected b c h x₀ y₀ n / stepRateRatio b c h *
        ((1 + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ n) /
          (1 + b * h + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ n)) := by
  rw [exactInfected_eq_prod_range, exactInfected_eq_prod_range, Finset.prod_range_succ, pow_succ,
    div_mul_eq_div_div]
  ring

/-- Strict positivity of `exactSusceptible b c h x₀ y₀ n` for `b, c, h > 0` and `x₀, y₀ > 0`. -/
theorem exactSusceptible_pos {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (n : ℕ) :
    0 < exactSusceptible b c h x₀ y₀ n := by
  rw [exactSusceptible_eq_prod_range]
  have hκ : 0 < susceptibleRatio x₀ y₀ := susceptibleRatio_pos hx₀ hy₀
  have hξ : 0 < stepRateRatio b c h := stepRateRatio_pos hb hc hh
  refine mul_pos hx₀ (Finset.prod_pos fun k _ ↦ ?_)
  have hbh : 0 < b * h := mul_pos hb hh
  positivity

/-- Strict positivity of `exactInfected b c h x₀ y₀ n` for `b, c, h > 0` and `x₀, y₀ > 0`. -/
theorem exactInfected_pos {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (n : ℕ) :
    0 < exactInfected b c h x₀ y₀ n := by
  rw [exactInfected_eq_prod_range]
  have hκ : 0 < susceptibleRatio x₀ y₀ := susceptibleRatio_pos hx₀ hy₀
  have hξ : 0 < stepRateRatio b c h := stepRateRatio_pos hb hc hh
  refine mul_pos (div_pos hy₀ (pow_pos hξ n)) (Finset.prod_pos fun k _ ↦ ?_)
  have hbh : 0 < b * h := mul_pos hb hh
  positivity

/-- Exact geometric ratio law `exactSusceptible ... n / exactInfected ... n = κ̄ * ξ^n`. -/
theorem exactSusceptible_div_exactInfected {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (n : ℕ) :
    exactSusceptible b c h x₀ y₀ n / exactInfected b c h x₀ y₀ n =
      susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ n := by
  have hκ : 0 < susceptibleRatio x₀ y₀ := susceptibleRatio_pos hx₀ hy₀
  have hξ : 0 < stepRateRatio b c h := stepRateRatio_pos hb hc hh
  have hprod : 0 < ∏ k ∈ Finset.range n,
      (1 + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ k) /
        (1 + b * h + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ k) := by
    refine Finset.prod_pos fun k _ ↦ ?_
    have hbh : 0 < b * h := mul_pos hb hh
    positivity
  rw [exactSusceptible_eq_prod_range, exactInfected_eq_prod_range, susceptibleRatio_def]
  have hξn : stepRateRatio b c h ^ n ≠ 0 := (pow_pos hξ n).ne'
  field_simp [hy₀.ne', hξn, hprod.ne']

/-- The closed-form triple `(exactSusceptible, exactInfected, exactRemoved)` satisfies the explicit
NSFD SIR scheme for all `b, c, h > 0`, `x₀, y₀ > 0`, and `z₀ : ℝ`. -/
theorem exactSolution_isExplicitNSFDSIRSol {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (z₀ : ℝ) :
    IsExplicitNSFDSIRSol b c h
      (exactSusceptible b c h x₀ y₀)
      (exactInfected b c h x₀ y₀)
      (exactRemoved b c h x₀ y₀ z₀) := by
  intro n
  set xn := exactSusceptible b c h x₀ y₀ n
  set yn := exactInfected b c h x₀ y₀ n
  have hxn : 0 < xn := exactSusceptible_pos hb hc hh hx₀ hy₀ n
  have hyn : 0 < yn := exactInfected_pos hb hc hh hx₀ hy₀ n
  have hbh : 0 < 1 + b * h := by positivity
  have hch : 0 < 1 + c * h := by positivity
  have hden : 0 < xn + yn * (1 + b * h) := by positivity
  have hratio : susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ n = xn / yn :=
    (exactSusceptible_div_exactInfected hb hc hh hx₀ hy₀ n).symm
  have hfactor : (1 + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ n) /
      (1 + b * h + susceptibleRatio x₀ y₀ * stepRateRatio b c h ^ n) =
      (xn + yn) / (xn + yn * (1 + b * h)) := by
    rw [hratio]
    have hden' : 0 < 1 + b * h + xn / yn := by positivity
    field_simp [hyn.ne', hden.ne', hden'.ne']
    ring
  have hx_succ : exactSusceptible b c h x₀ y₀ (n + 1) =
      xn * (xn + yn) / (xn + yn * (1 + b * h)) := by
    rw [exactSusceptible_succ, hfactor]
    change xn * ((xn + yn) / (xn + yn * (1 + b * h))) = _
    rw [mul_div_assoc]
  have hy_succ : exactInfected b c h x₀ y₀ (n + 1) =
      yn * (1 + b * h) * (xn + yn) / ((1 + c * h) * (xn + yn * (1 + b * h))) := by
    rw [exactInfected_succ, hfactor, stepRateRatio_def]
    change yn / ((1 + c * h) / (1 + b * h)) * ((xn + yn) / (xn + yn * (1 + b * h))) = _
    rw [div_div_eq_mul_div, div_mul_div_comm]
  have hz_succ : exactRemoved b c h x₀ y₀ z₀ (n + 1) =
      c * h * yn * (1 + b * h) * (xn + yn) / ((1 + c * h) * (xn + yn * (1 + b * h))) +
        exactRemoved b c h x₀ y₀ z₀ n := by
    rw [exactRemoved_eq_sub, exactRemoved_eq_sub, hx_succ, hy_succ]
    change (x₀ + y₀ + z₀) - xn * (xn + yn) / (xn + yn * (1 + b * h)) -
        yn * (1 + b * h) * (xn + yn) / ((1 + c * h) * (xn + yn * (1 + b * h))) =
      c * h * yn * (1 + b * h) * (xn + yn) / ((1 + c * h) * (xn + yn * (1 + b * h))) +
        (x₀ + y₀ + z₀ - xn - yn)
    have hsum := nsfd_fraction_sum (x := xn) (y := yn) hch.ne' hden.ne'
    linarith
  exact ⟨hch.ne', hden.ne', hx_succ, hy_succ, hz_succ⟩

/-- The closed-form triple `(exactSusceptible, exactInfected, exactRemoved)` satisfies the implicit
NSFD SIR scheme for all `b, c, h > 0`, `x₀, y₀ > 0`, and `z₀ : ℝ`. -/
theorem exactSolution_isImplicitNSFDSIRSol {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (z₀ : ℝ) :
    IsImplicitNSFDSIRSol b c h
      (exactSusceptible b c h x₀ y₀)
      (exactInfected b c h x₀ y₀)
      (exactRemoved b c h x₀ y₀ z₀) := by
  have hx0 : 0 < exactSusceptible b c h x₀ y₀ 0 := by simpa using hx₀
  have hy0 : 0 < exactInfected b c h x₀ y₀ 0 := by simpa using hy₀
  exact (isImplicitNSFDSIRSol_iff_isExplicitNSFDSIRSol hb hc hh hx0 hy0).2
    (exactSolution_isExplicitNSFDSIRSol hb hc hh hx₀ hy₀ z₀)

/-- Characterization of explicit NSFD SIR trajectories: for `b, c, h > 0` and initial values
`x 0 = x₀ > 0`, `y 0 = y₀ > 0`, `z 0 = z₀`, `(x, y, z)` satisfies `IsExplicitNSFDSIRSol b c h x y z`
if and only if it equals `(exactSusceptible, exactInfected, exactRemoved)` at every `n : ℕ`. -/
theorem isExplicitNSFDSIRSol_iff_eq_exactSolution {b c h x₀ y₀ z₀ : ℝ} {x y z : ℕ → ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hx0 : x 0 = x₀) (hy0 : y 0 = y₀) (hz0 : z 0 = z₀) :
    IsExplicitNSFDSIRSol b c h x y z ↔
      ∀ n : ℕ, x n = exactSusceptible b c h x₀ y₀ n ∧
        y n = exactInfected b c h x₀ y₀ n ∧
        z n = exactRemoved b c h x₀ y₀ z₀ n := by
  constructor
  · intro hsol n
    have hexact := exactSolution_isExplicitNSFDSIRSol hb hc hh hx₀ hy₀ z₀
    have horb := orbit_eq_iterate_nsfdStep_of_isExplicitNSFDSIRSol hsol n
    have horb_ex := orbit_eq_iterate_nsfdStep_of_isExplicitNSFDSIRSol hexact n
    rw [hx0, hy0, hz0] at horb
    rw [exactSusceptible_zero, exactInfected_zero, exactRemoved_zero] at horb_ex
    have heq : (x n, y n, z n) =
        (exactSusceptible b c h x₀ y₀ n,
         exactInfected b c h x₀ y₀ n,
         exactRemoved b c h x₀ y₀ z₀ n) := horb.trans horb_ex.symm
    exact ⟨congrArg Prod.fst heq, congrArg (fun q ↦ q.2.1) heq,
      congrArg (fun q ↦ q.2.2) heq⟩
  · intro hxyz
    have hx_eq : x = exactSusceptible b c h x₀ y₀ := funext fun n ↦ (hxyz n).1
    have hy_eq : y = exactInfected b c h x₀ y₀ := funext fun n ↦ (hxyz n).2.1
    have hz_eq : z = exactRemoved b c h x₀ y₀ z₀ := funext fun n ↦ (hxyz n).2.2
    rw [hx_eq, hy_eq, hz_eq]
    exact exactSolution_isExplicitNSFDSIRSol hb hc hh hx₀ hy₀ z₀

/-- Characterization of implicit NSFD SIR trajectories: for `b, c, h > 0` and initial values
`x 0 = x₀ > 0`, `y 0 = y₀ > 0`, `z 0 = z₀`, `(x, y, z)` satisfies `IsImplicitNSFDSIRSol b c h x y z`
if and only if it equals `(exactSusceptible, exactInfected, exactRemoved)` at every `n : ℕ`. -/
theorem isImplicitNSFDSIRSol_iff_eq_exactSolution {b c h x₀ y₀ z₀ : ℝ} {x y z : ℕ → ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hx0 : x 0 = x₀) (hy0 : y 0 = y₀) (hz0 : z 0 = z₀) :
    IsImplicitNSFDSIRSol b c h x y z ↔
      ∀ n : ℕ, x n = exactSusceptible b c h x₀ y₀ n ∧
        y n = exactInfected b c h x₀ y₀ n ∧
        z n = exactRemoved b c h x₀ y₀ z₀ n := by
  rw [isImplicitNSFDSIRSol_iff_isExplicitNSFDSIRSol hb hc hh (hx0.symm ▸ hx₀) (hy0.symm ▸ hy₀),
    isExplicitNSFDSIRSol_iff_eq_exactSolution hb hc hh hx₀ hy₀ hx0 hy0 hz0]

/-- Non-negativity of `exactRemoved b c h x₀ y₀ z₀ n` for `b, c, h > 0`, `x₀, y₀ > 0`, and
`z₀ ≥ 0`. -/
theorem exactRemoved_nonneg {b c h x₀ y₀ z₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hz₀ : 0 ≤ z₀)
    (n : ℕ) :
    0 ≤ exactRemoved b c h x₀ y₀ z₀ n := by
  have hsol := exactSolution_isExplicitNSFDSIRSol hb hc hh hx₀ hy₀ z₀
  have hx0 : 0 < exactSusceptible b c h x₀ y₀ 0 := by simpa using hx₀
  have hy0 : 0 < exactInfected b c h x₀ y₀ 0 := by simpa using hy₀
  have hz0 : 0 ≤ exactRemoved b c h x₀ y₀ z₀ 0 := by simpa using hz₀
  exact (nonneg_of_isExplicitNSFDSIRSol hb hc hh hx0 hy0 hz0 hsol n).2.2

/-- Strict decrease of `exactSusceptible b c h x₀ y₀` at every step `n` for `b, c, h > 0` and
`x₀, y₀ > 0`. -/
theorem exactSusceptible_succ_lt {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (n : ℕ) :
    exactSusceptible b c h x₀ y₀ (n + 1) < exactSusceptible b c h x₀ y₀ n :=
  susceptible_succ_lt_of_isExplicitNSFDSIRSol hb hc hh
    (by simpa using hx₀) (by simpa using hy₀)
    (exactSolution_isExplicitNSFDSIRSol hb hc hh hx₀ hy₀ 0) n

/-- Strict increase of `exactRemoved b c h x₀ y₀ z₀` at every step `n` for `b, c, h > 0`,
`x₀, y₀ > 0`, and any `z₀ : ℝ`. -/
theorem exactRemoved_lt_succ {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (z₀ : ℝ) (n : ℕ) :
    exactRemoved b c h x₀ y₀ z₀ n < exactRemoved b c h x₀ y₀ z₀ (n + 1) :=
  removed_lt_succ_of_isExplicitNSFDSIRSol hb hc hh
    (by simpa using hx₀) (by simpa using hy₀)
    (exactSolution_isExplicitNSFDSIRSol hb hc hh hx₀ hy₀ z₀) n

/-- Geometric-power simplification of `exactSusceptible b b h x₀ y₀ n` when `c = b` and
`b, h > 0`. -/
theorem exactSusceptible_of_eq {b h x₀ y₀ : ℝ} (hb : 0 < b) (hh : 0 < h) (n : ℕ) :
    exactSusceptible b b h x₀ y₀ n =
      x₀ * ((1 + susceptibleRatio x₀ y₀) / (1 + b * h + susceptibleRatio x₀ y₀)) ^ n := by
  have hbh : 1 + b * h ≠ 0 := (add_pos zero_lt_one (mul_pos hb hh)).ne'
  rw [exactSusceptible_eq_prod_range, stepRateRatio_self hbh]
  simp [div_pow]

/-- Geometric-power simplification of `exactInfected b b h x₀ y₀ n` when `c = b` and `b, h > 0`. -/
theorem exactInfected_of_eq {b h x₀ y₀ : ℝ} (hb : 0 < b) (hh : 0 < h) (n : ℕ) :
    exactInfected b b h x₀ y₀ n =
      y₀ * ((1 + susceptibleRatio x₀ y₀) / (1 + b * h + susceptibleRatio x₀ y₀)) ^ n := by
  have hbh : 1 + b * h ≠ 0 := (add_pos zero_lt_one (mul_pos hb hh)).ne'
  rw [exactInfected_eq_prod_range, stepRateRatio_self hbh]
  simp [div_pow]

/-- Strict antitone property of `exactSusceptible b c h x₀ y₀` for `b, c, h > 0` and
`x₀, y₀ > 0`. -/
theorem strictAnti_exactSusceptible {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) :
    StrictAnti (exactSusceptible b c h x₀ y₀) :=
  strictAnti_nat_of_succ_lt (exactSusceptible_succ_lt hb hc hh hx₀ hy₀)

/-- Strict monotonicity of `exactRemoved b c h x₀ y₀ z₀` for `b, c, h > 0`, `x₀, y₀ > 0`, and any
`z₀ : ℝ`. -/
theorem strictMono_exactRemoved {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (z₀ : ℝ) :
    StrictMono (exactRemoved b c h x₀ y₀ z₀) :=
  strictMono_nat_of_lt_succ (exactRemoved_lt_succ hb hc hh hx₀ hy₀ z₀)

/-- Population upper bounds on `(exactSusceptible, exactInfected, exactRemoved)` for `b, c, h > 0`,
`x₀, y₀ > 0`, and `z₀ ≥ 0`. -/
theorem exactSolution_bounded {b c h x₀ y₀ z₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hz₀ : 0 ≤ z₀)
    (n : ℕ) :
    exactSusceptible b c h x₀ y₀ n ≤ x₀ + y₀ + z₀ ∧
      exactInfected b c h x₀ y₀ n ≤ x₀ + y₀ + z₀ ∧
      exactRemoved b c h x₀ y₀ z₀ n ≤ x₀ + y₀ + z₀ :=
  bounded_of_isExplicitNSFDSIRSol hb hc hh hx₀ hy₀ hz₀
    (exactSolution_isExplicitNSFDSIRSol hb hc hh hx₀ hy₀ z₀)
    (exactSusceptible_zero b c h x₀ y₀)
    (exactInfected_zero b c h x₀ y₀)
    (exactRemoved_zero b c h x₀ y₀ z₀) n

end Papers.arxiv_2409_09157.DiscreteSIR
