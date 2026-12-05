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
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous-Time and Prior Discrete-Time SIR Models with Exact Solutions

Formalization of Section 2 (`\label{sec2}`) of Márcia Lemos-Silva, Sandra Vaz, and
Delfim F. M. Torres, *Exact solution for a discrete-time SIR model* (`arXiv:2409.09157v1`),
covering the classical autonomous continuous-time Bailey SIR system and Gleissner's closed-form
solution, the Bohner–Streipert–Torres non-autonomous continuous-time SIR system and closed-form
integral representation, and the Bohner–Streipert–Torres discrete-time dynamic SIR system together
with its positivity failure analysis.

## Main declarations

- **Autonomous continuous-time SIR model**:
  - `DiscreteSIR.IsAutonomousContinuousSIRSol`: solution predicate on `Set.Ici t₀` with explicit
    non-negativity and `x t + y t ≠ 0` domain guard.
  - `DiscreteSIR.autonomous_continuous_sir_hasDerivWithinAt_sum`,
    `DiscreteSIR.autonomous_continuous_sir_sum_eq`,
    `DiscreteSIR.autonomous_continuous_sir_removed_eq`: conservation of total population.
  - `DiscreteSIR.gleissnerSusceptible`, `DiscreteSIR.gleissnerInfected`,
    `DiscreteSIR.gleissnerRemoved`: Gleissner's closed-form expressions.
  - `DiscreteSIR.gleissner_isAutonomousContinuousSIRSol`: proof that Gleissner's formulas solve the
    autonomous continuous-time SIR system with positive susceptible and infected compartments,
    non-negative removed compartment, strictly decreasing susceptible compartment, and constant
    total population.
- **Non-autonomous continuous-time SIR model**:
  - `DiscreteSIR.IsNonautonomousContinuousSIRSol`,
    `DiscreteSIR.nonautonomous_continuous_sir_sum_eq`: non-autonomous solution predicate and
    conservation law on `Set.Ici t₀`.
  - `DiscreteSIR.nonautoSusceptible`, `DiscreteSIR.nonautoInfectedLiteral`,
    `DiscreteSIR.nonautoInfected`, `DiscreteSIR.nonautoRemoved`: integral formulas for the
    non-autonomous continuous-time SIR model (both literal and inner-sign-repaired forms for the
    infected compartment).
  - `DiscreteSIR.nonautoInfectedLiteral_counterexample`: counterexample showing that the literal
    inner integrand `c - b` in the infected formula neither agrees with Gleissner's formula for
    constant rates nor solves the autonomous SIR system.
  - `DiscreteSIR.nonauto_eq_gleissner_of_const`,
    `DiscreteSIR.nonauto_isNonautonomousContinuousSIRSol`: reduction to Gleissner's formulas for
    constant distinct rates and exact solution theorem for continuous positive rates.
- **Prior discrete-time SIR model**:
  - `DiscreteSIR.discreteTimeGrid`, `DiscreteSIR.IsPriorDiscreteSIRSol`,
    `DiscreteSIR.priorDiscrete_sum_eq`: unit-step time grid `ℤ_{t₀}` and implicit discrete-time SIR
    system with population conservation.
  - `DiscreteSIR.priorDiscrete_infected_add_one`,
    `DiscreteSIR.priorDiscrete_susceptible_add_one`: explicit one-step formulas when the algebraic
    denominator `(1 + c t) * (x t + y t) - b t * x t` is nonzero.
  - `DiscreteSIR.priorDiscrete_example_x_one_eq`: formalization of the numerical example
    (`x₀ = 3/5`, `y₀ = 2/5`, `z₀ = 0`, `b ≡ 3/2`, `c ≡ 1/10`) giving `x 1 = -6/5 < 0`, together
    with existence of a global solution on `discreteTimeGrid 0`.
  - `DiscreteSIR.priorDiscrete_prop1_counterexample`: counterexample to the unqualified discrete
    negativity claim (`t₀ = 0`, `x₀ = 1`, `y₀ = 1/10`, `z₀ = 0`, `b ≡ 5`, `c ≡ 1`), exhibiting a
    global solution and proving that every solution keeps `0 < x τ` across the entire discrete grid.
  - `DiscreteSIR.priorDiscrete_exists_neg_susceptible_of_pos_denom`,
    `DiscreteSIR.priorDiscrete_neg_susceptible_or_infected_of_gt_one_add`: sharp repaired discrete
    negativity theorems (negativity of `x (t₀ + 1)` under positive one-step denominator, and
    `x (t₀ + 1) * y (t₀ + 1) < 0` unconditionally under `1 + c t < b t`).

## Source correspondence

* `Lemos-Silva_Vaz_Torres-final.tex`, Section 2 (`\label{sec2}`):
  - Eq. `\eqref{sir:continuous}` (lines 169–190): `DiscreteSIR.IsAutonomousContinuousSIRSol`,
    `DiscreteSIR.autonomous_continuous_sir_hasDerivWithinAt_sum`,
    `DiscreteSIR.autonomous_continuous_sir_sum_eq`,
    `DiscreteSIR.autonomous_continuous_sir_removed_eq`.
  - Eq. `\eqref{continuous:solution}` (lines 192–205): `DiscreteSIR.gleissnerSusceptible`,
    `DiscreteSIR.gleissnerInfected`, `DiscreteSIR.gleissnerRemoved`,
    `DiscreteSIR.gleissner_isAutonomousContinuousSIRSol`.
  - Eq. `\eqref{continuous:solution2}` (lines 207–222):
    `DiscreteSIR.IsNonautonomousContinuousSIRSol`, `DiscreteSIR.nonautoSusceptible`,
    `DiscreteSIR.nonautoInfectedLiteral`, `DiscreteSIR.nonautoInfected`,
    `DiscreteSIR.nonautoRemoved`, `DiscreteSIR.nonautoInfectedLiteral_counterexample`,
    `DiscreteSIR.nonauto_eq_gleissner_of_const`,
    `DiscreteSIR.nonauto_isNonautonomousContinuousSIRSol`.
  - Eq. `\eqref{sir:discrete:dynamic}`, numerical example, and Proposition 1 (lines 224–262):
    `DiscreteSIR.discreteTimeGrid`, `DiscreteSIR.IsPriorDiscreteSIRSol`,
    `DiscreteSIR.priorDiscrete_infected_add_one`, `DiscreteSIR.priorDiscrete_susceptible_add_one`,
    `DiscreteSIR.priorDiscrete_example_x_one_eq`, `DiscreteSIR.priorDiscrete_prop1_counterexample`,
    `DiscreteSIR.priorDiscrete_exists_neg_susceptible_of_pos_denom`,
    `DiscreteSIR.priorDiscrete_neg_susceptible_or_infected_of_gt_one_add`.

## Formalization notes

* Section 2 of `arXiv:2409.09157v1` contains two statement discrepancies documented via compiling
  counterexamples and sharp repaired theorems in this module:
  1. In Eq. `\eqref{continuous:solution2}` (lines 215–216), the inner integral in `y(t)` is printed
     with integrand `(c - b)(τ)` rather than `(b - c)(τ)`; see
     `Papers.arxiv_2409_09157.DiscreteSIR.nonautoInfectedLiteral_counterexample`,
     `Papers.arxiv_2409_09157.DiscreteSIR.nonauto_eq_gleissner_of_const`, and
     `Papers.arxiv_2409_09157.DiscreteSIR.nonauto_isNonautonomousContinuousSIRSol`.
  2. In Proposition 1 (lines 245–262), concluding `x(t + 1) < 0` from `b(t) > 1 + c(t)` tacitly
     requires `(1 + c(t))(x(t) + y(t)) - b(t) x(t) > 0`; when this denominator is negative,
     `y(t + 1) < 0` while `x` can remain strictly positive for all discrete times. See
     `Papers.arxiv_2409_09157.DiscreteSIR.priorDiscrete_prop1_counterexample`,
     `Papers.arxiv_2409_09157.DiscreteSIR.priorDiscrete_exists_neg_susceptible_of_pos_denom`, and
     `Papers.arxiv_2409_09157.DiscreteSIR.priorDiscrete_neg_susceptible_or_infected_of_gt_one_add`.
-/

public section

namespace Papers.arxiv_2409_09157.DiscreteSIR

/-! ### 1. Autonomous continuous-time SIR system -/

/-- Solution predicate for Bailey's autonomous continuous-time SIR differential system on
`Set.Ici t₀`, including compartment non-negativity and the nonzero-denominator condition
`x t + y t ≠ 0`. -/
def IsAutonomousContinuousSIRSol (b c t₀ : ℝ) (x y z : ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Ici t₀,
    0 ≤ x t ∧ 0 ≤ y t ∧ 0 ≤ z t ∧ x t + y t ≠ 0 ∧
      HasDerivWithinAt x (-(b * x t * y t / (x t + y t))) (Set.Ici t₀) t ∧
      HasDerivWithinAt y (b * x t * y t / (x t + y t) - c * y t) (Set.Ici t₀) t ∧
      HasDerivWithinAt z (c * y t) (Set.Ici t₀) t

/-- Definitional unfolding of `IsAutonomousContinuousSIRSol`. -/
theorem isAutonomousContinuousSIRSol_def (b c t₀ : ℝ) (x y z : ℝ → ℝ) :
    IsAutonomousContinuousSIRSol b c t₀ x y z ↔
      ∀ t ∈ Set.Ici t₀,
        0 ≤ x t ∧ 0 ≤ y t ∧ 0 ≤ z t ∧ x t + y t ≠ 0 ∧
          HasDerivWithinAt x (-(b * x t * y t / (x t + y t))) (Set.Ici t₀) t ∧
          HasDerivWithinAt y (b * x t * y t / (x t + y t) - c * y t) (Set.Ici t₀) t ∧
          HasDerivWithinAt z (c * y t) (Set.Ici t₀) t := by
  rfl

@[simp, grind =]
theorem isAutonomousContinuousSIRSol_iff {b c t₀ : ℝ} {x y z : ℝ → ℝ} :
    IsAutonomousContinuousSIRSol b c t₀ x y z ↔
      ∀ t ∈ Set.Ici t₀,
        0 ≤ x t ∧ 0 ≤ y t ∧ 0 ≤ z t ∧ x t + y t ≠ 0 ∧
          HasDerivWithinAt x (-(b * x t * y t / (x t + y t))) (Set.Ici t₀) t ∧
          HasDerivWithinAt y (b * x t * y t / (x t + y t) - c * y t) (Set.Ici t₀) t ∧
          HasDerivWithinAt z (c * y t) (Set.Ici t₀) t := by
  rfl

private lemma eq_init_of_hasDerivWithinAt_zero (f : ℝ → ℝ) {t₀ t : ℝ}
    (hf : ∀ s ∈ Set.Ici t₀, HasDerivWithinAt f 0 (Set.Ici t₀) s) (ht : t ∈ Set.Ici t₀) :
    f t = f t₀ := by
  have ht₀ : t₀ ∈ Set.Ici t₀ := Set.mem_Ici.mpr le_rfl
  have hle :=
    (convex_Ici t₀).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun _ ↦ (0 : ℝ)) (C := 0) hf (fun _ _ ↦ by simp) ht₀ ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle

/-- For any solution of the autonomous continuous-time SIR system on `Set.Ici t₀`, the total
population `s ↦ x s + y s + z s` has zero derivative within `Set.Ici t₀` at every
`t ∈ Set.Ici t₀`. -/
theorem autonomous_continuous_sir_hasDerivWithinAt_sum {b c t₀ t : ℝ} {x y z : ℝ → ℝ}
    (h : IsAutonomousContinuousSIRSol b c t₀ x y z) (ht : t ∈ Set.Ici t₀) :
    HasDerivWithinAt (fun s ↦ x s + y s + z s) 0 (Set.Ici t₀) t := by
  rcases h t ht with ⟨_, _, _, _, hdx, hdy, hdz⟩
  convert (hdx.add hdy).add hdz using 1
  ring

/-- Conservation of total population for any solution of the autonomous continuous-time SIR system
on `Set.Ici t₀`. -/
theorem autonomous_continuous_sir_sum_eq {b c t₀ t : ℝ} {x y z : ℝ → ℝ}
    (h : IsAutonomousContinuousSIRSol b c t₀ x y z) (ht : t ∈ Set.Ici t₀) :
    x t + y t + z t = x t₀ + y t₀ + z t₀ :=
  eq_init_of_hasDerivWithinAt_zero (fun s ↦ x s + y s + z s)
    (fun _ hs ↦ autonomous_continuous_sir_hasDerivWithinAt_sum h hs) ht

/-- For any solution of the autonomous continuous-time SIR system on `Set.Ici t₀`, the removed
compartment is determined by `z t = (x t₀ + y t₀ + z t₀) - x t - y t`. -/
theorem autonomous_continuous_sir_removed_eq {b c t₀ t : ℝ} {x y z : ℝ → ℝ}
    (h : IsAutonomousContinuousSIRSol b c t₀ x y z) (ht : t ∈ Set.Ici t₀) :
    z t = (x t₀ + y t₀ + z t₀) - x t - y t := by
  have hsum := autonomous_continuous_sir_sum_eq h ht
  linarith

/-! ### 2. Gleissner's closed-form autonomous SIR solution -/

/-- Gleissner's closed-form susceptible trajectory for the autonomous continuous-time SIR model
with `b ≠ c` and ratio `κ = y₀ / x₀`. -/
noncomputable def gleissnerSusceptible (b c t₀ x₀ y₀ t : ℝ) : ℝ :=
  x₀ * (1 + y₀ / x₀) ^ (b / (b - c)) *
    (1 + y₀ / x₀ * Real.exp ((b - c) * (t - t₀))) ^ (-(b / (b - c)))

/-- Gleissner's closed-form infected trajectory for the autonomous continuous-time SIR model
with `b ≠ c` and ratio `κ = y₀ / x₀`. -/
noncomputable def gleissnerInfected (b c t₀ x₀ y₀ t : ℝ) : ℝ :=
  y₀ * (1 + y₀ / x₀) ^ (b / (b - c)) *
    (1 + y₀ / x₀ * Real.exp ((b - c) * (t - t₀))) ^ (-(b / (b - c))) *
    Real.exp ((b - c) * (t - t₀))

/-- Gleissner's closed-form removed trajectory for the autonomous continuous-time SIR model
with `b ≠ c` and total initial population `N = x₀ + y₀ + z₀`. -/
noncomputable def gleissnerRemoved (b c t₀ x₀ y₀ z₀ t : ℝ) : ℝ :=
  (x₀ + y₀ + z₀) -
    (x₀ + y₀) ^ (b / (b - c)) * (x₀ + y₀ * Real.exp ((b - c) * (t - t₀))) ^ (-(c / (b - c)))

/-- Definitional unfolding of `gleissnerSusceptible`. -/
theorem gleissnerSusceptible_def (b c t₀ x₀ y₀ t : ℝ) :
    gleissnerSusceptible b c t₀ x₀ y₀ t =
      x₀ * (1 + y₀ / x₀) ^ (b / (b - c)) *
        (1 + y₀ / x₀ * Real.exp ((b - c) * (t - t₀))) ^ (-(b / (b - c))) := by
  rfl

/-- Definitional unfolding of `gleissnerInfected`. -/
theorem gleissnerInfected_def (b c t₀ x₀ y₀ t : ℝ) :
    gleissnerInfected b c t₀ x₀ y₀ t =
      y₀ * (1 + y₀ / x₀) ^ (b / (b - c)) *
        (1 + y₀ / x₀ * Real.exp ((b - c) * (t - t₀))) ^ (-(b / (b - c))) *
        Real.exp ((b - c) * (t - t₀)) := by
  rfl

/-- Definitional unfolding of `gleissnerRemoved`. -/
theorem gleissnerRemoved_def (b c t₀ x₀ y₀ z₀ t : ℝ) :
    gleissnerRemoved b c t₀ x₀ y₀ z₀ t =
      (x₀ + y₀ + z₀) -
        (x₀ + y₀) ^ (b / (b - c)) *
          (x₀ + y₀ * Real.exp ((b - c) * (t - t₀))) ^ (-(c / (b - c))) := by
  rfl

/-- Positivity of `gleissnerSusceptible` at all real times when `0 < x₀` and `0 < y₀`. -/
theorem gleissnerSusceptible_pos {b c t₀ x₀ y₀ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (t : ℝ) :
    0 < gleissnerSusceptible b c t₀ x₀ y₀ t := by
  rw [gleissnerSusceptible_def]
  have h1 : 0 < 1 + y₀ / x₀ := by positivity
  have h2 : 0 < 1 + y₀ / x₀ * Real.exp ((b - c) * (t - t₀)) := by positivity
  exact mul_pos (mul_pos hx₀ (Real.rpow_pos_of_pos h1 _)) (Real.rpow_pos_of_pos h2 _)

/-- Positivity of `gleissnerInfected` at all real times when `0 < x₀` and `0 < y₀`. -/
theorem gleissnerInfected_pos {b c t₀ x₀ y₀ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (t : ℝ) :
    0 < gleissnerInfected b c t₀ x₀ y₀ t := by
  rw [gleissnerInfected_def]
  have h1 : 0 < 1 + y₀ / x₀ := by positivity
  have h2 : 0 < 1 + y₀ / x₀ * Real.exp ((b - c) * (t - t₀)) := by positivity
  exact mul_pos
    (mul_pos (mul_pos hy₀ (Real.rpow_pos_of_pos h1 _)) (Real.rpow_pos_of_pos h2 _))
    (Real.exp_pos _)

/-- Exact population identity `x(t) + y(t) + z(t) = x₀ + y₀ + z₀` for Gleissner's closed-form
expressions across all `t : ℝ` when `b ≠ c`, `0 < x₀`, and `0 < y₀`. -/
theorem gleissner_sum_eq {b c x₀ y₀ : ℝ} (hbc : b ≠ c) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (t₀ z₀ t : ℝ) :
    gleissnerSusceptible b c t₀ x₀ y₀ t + gleissnerInfected b c t₀ x₀ y₀ t +
      gleissnerRemoved b c t₀ x₀ y₀ z₀ t = x₀ + y₀ + z₀ := by
  rw [gleissnerSusceptible_def, gleissnerInfected_def, gleissnerRemoved_def]
  set E := Real.exp ((b - c) * (t - t₀))
  set p := b / (b - c)
  have hE : 0 < E := Real.exp_pos _
  have hsub : b - c ≠ 0 := sub_ne_zero.mpr hbc
  have hx₀_ne : x₀ ≠ 0 := hx₀.ne'
  have hxy₀ : 0 < x₀ + y₀ := by linarith
  have hxyE : 0 < x₀ + y₀ * E := by positivity
  have h1 : 1 + y₀ / x₀ = (x₀ + y₀) / x₀ := by field_simp
  have h2 : 1 + y₀ / x₀ * E = (x₀ + y₀ * E) / x₀ := by field_simp
  have hsum_xy :
      x₀ * (1 + y₀ / x₀) ^ p * (1 + y₀ / x₀ * E) ^ (-p) +
        y₀ * (1 + y₀ / x₀) ^ p * (1 + y₀ / x₀ * E) ^ (-p) * E =
      (x₀ + y₀) ^ p * (x₀ + y₀ * E) ^ (-(c / (b - c))) := by
    have hfactor :
        x₀ * (1 + y₀ / x₀) ^ p * (1 + y₀ / x₀ * E) ^ (-p) +
          y₀ * (1 + y₀ / x₀) ^ p * (1 + y₀ / x₀ * E) ^ (-p) * E =
        (1 + y₀ / x₀) ^ p * (1 + y₀ / x₀ * E) ^ (-p) * (x₀ + y₀ * E) := by ring
    rw [hfactor, h1, h2, Real.div_rpow hxy₀.le hx₀.le p, Real.div_rpow hxyE.le hx₀.le (-p)]
    have hxpow : x₀ ^ p * x₀ ^ (-p) = 1 := by
      rw [← Real.rpow_add hx₀, add_neg_cancel, Real.rpow_zero]
    have hcancel :
        (x₀ + y₀) ^ p / x₀ ^ p * ((x₀ + y₀ * E) ^ (-p) / x₀ ^ (-p)) =
          (x₀ + y₀) ^ p * (x₀ + y₀ * E) ^ (-p) := by
      rw [div_mul_div_comm, hxpow, div_one]
    rw [hcancel, mul_assoc, ← Real.rpow_add_one hxyE.ne' (-p)]
    congr 2
    dsimp [p]
    have hdiff : b / (b - c) - c / (b - c) = 1 := by
      rw [← sub_div, div_self hsub]
    linarith
  linarith [hsum_xy]

@[simp]
theorem gleissnerSusceptible_init {b c t₀ x₀ y₀ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) :
    gleissnerSusceptible b c t₀ x₀ y₀ t₀ = x₀ := by
  rw [gleissnerSusceptible_def, sub_self, mul_zero, Real.exp_zero, mul_one, mul_assoc,
    ← Real.rpow_add (by positivity : 0 < 1 + y₀ / x₀), add_neg_cancel, Real.rpow_zero, mul_one]

@[simp]
theorem gleissnerInfected_init {b c t₀ x₀ y₀ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) :
    gleissnerInfected b c t₀ x₀ y₀ t₀ = y₀ := by
  rw [gleissnerInfected_def, sub_self, mul_zero, Real.exp_zero, mul_one, mul_one, mul_assoc,
    ← Real.rpow_add (by positivity : 0 < 1 + y₀ / x₀), add_neg_cancel, Real.rpow_zero, mul_one]

@[simp]
theorem gleissnerRemoved_init {b c t₀ x₀ y₀ z₀ : ℝ} (hbc : b ≠ c) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) :
    gleissnerRemoved b c t₀ x₀ y₀ z₀ t₀ = z₀ := by
  have hsum := gleissner_sum_eq hbc hx₀ hy₀ t₀ z₀ t₀
  rw [gleissnerSusceptible_init hx₀ hy₀, gleissnerInfected_init hx₀ hy₀] at hsum
  linarith

private lemma hasDerivAt_gleissnerSusceptible {b c t₀ x₀ y₀ : ℝ}
    (hbc : b ≠ c) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (t : ℝ) :
    HasDerivAt (gleissnerSusceptible b c t₀ x₀ y₀)
      (-(b * gleissnerSusceptible b c t₀ x₀ y₀ t * gleissnerInfected b c t₀ x₀ y₀ t /
        (gleissnerSusceptible b c t₀ x₀ y₀ t + gleissnerInfected b c t₀ x₀ y₀ t))) t := by
  have hsub : b - c ≠ 0 := sub_ne_zero.mpr hbc
  have hx₀_ne : x₀ ≠ 0 := hx₀.ne'
  set E : ℝ → ℝ := fun s ↦ Real.exp ((b - c) * (s - t₀))
  set u : ℝ → ℝ := fun s ↦ 1 + y₀ / x₀ * E s
  have hu_pos : 0 < u t := by dsimp [u, E]; positivity
  have hd_lin : HasDerivAt (fun s ↦ (b - c) * (s - t₀)) (b - c) t := by
    simpa using ((hasDerivAt_id t).sub_const t₀).const_mul (b - c)
  have hd_E : HasDerivAt E ((b - c) * E t) t := by
    simpa [E, mul_comm] using hd_lin.exp
  have hd_u : HasDerivAt u (y₀ / x₀ * ((b - c) * E t)) t := by
    simpa [u] using (hd_E.const_mul (y₀ / x₀)).const_add 1
  have hd_pow :
      HasDerivAt (fun s ↦ u s ^ (-(b / (b - c))))
        (y₀ / x₀ * ((b - c) * E t) * (-(b / (b - c))) * u t ^ (-(b / (b - c)) - 1)) t :=
    hd_u.rpow_const (Or.inl hu_pos.ne')
  have hd_x :
      HasDerivAt (gleissnerSusceptible b c t₀ x₀ y₀)
        (x₀ * (1 + y₀ / x₀) ^ (b / (b - c)) *
          (y₀ / x₀ * ((b - c) * E t) * (-(b / (b - c))) * u t ^ (-(b / (b - c)) - 1))) t := by
    have hfun : gleissnerSusceptible b c t₀ x₀ y₀ =
        fun s ↦ x₀ * (1 + y₀ / x₀) ^ (b / (b - c)) * u s ^ (-(b / (b - c))) := by
      ext s; rw [gleissnerSusceptible_def]
    rw [hfun]
    exact hd_pow.const_mul (x₀ * (1 + y₀ / x₀) ^ (b / (b - c)))
  convert hd_x using 1
  rw [Real.rpow_sub_one hu_pos.ne', gleissnerSusceptible_def, gleissnerInfected_def]
  set C := (1 + y₀ / x₀) ^ (b / (b - c))
  set P := u t ^ (-(b / (b - c)))
  have hC_ne : C ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hP_ne : P ≠ 0 := (Real.rpow_pos_of_pos hu_pos _).ne'
  have hu_ne : u t ≠ 0 := hu_pos.ne'
  have hsum_eq : x₀ * C * P + y₀ * C * P * E t = x₀ * C * P * u t := by
    have hyx : y₀ / x₀ * x₀ = y₀ := div_mul_cancel₀ y₀ hx₀_ne
    dsimp [u]
    calc
      x₀ * C * P + y₀ * C * P * E t = x₀ * C * P + (y₀ / x₀ * x₀) * C * P * E t := by rw [hyx]
      _ = x₀ * C * P * (1 + y₀ / x₀ * E t) := by ring
  change -(b * (x₀ * C * P) * (y₀ * C * P * E t) / (x₀ * C * P + y₀ * C * P * E t)) =
    x₀ * C * (y₀ / x₀ * ((b - c) * E t) * (-(b / (b - c))) * (P / u t))
  rw [hsum_eq]
  field_simp [hx₀_ne, hC_ne, hP_ne, hu_ne, hsub]

private lemma hasDerivAt_gleissnerInfected {b c t₀ x₀ y₀ : ℝ}
    (hbc : b ≠ c) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (t : ℝ) :
    HasDerivAt (gleissnerInfected b c t₀ x₀ y₀)
      (b * gleissnerSusceptible b c t₀ x₀ y₀ t * gleissnerInfected b c t₀ x₀ y₀ t /
        (gleissnerSusceptible b c t₀ x₀ y₀ t + gleissnerInfected b c t₀ x₀ y₀ t) -
        c * gleissnerInfected b c t₀ x₀ y₀ t) t := by
  have hx₀_ne : x₀ ≠ 0 := hx₀.ne'
  have hrel :
      gleissnerInfected b c t₀ x₀ y₀ =
        fun s ↦ y₀ / x₀ * gleissnerSusceptible b c t₀ x₀ y₀ s *
          Real.exp ((b - c) * (s - t₀)) := by
    ext s
    rw [gleissnerInfected_def, gleissnerSusceptible_def]
    field_simp [hx₀_ne]
  have hd_x := hasDerivAt_gleissnerSusceptible (t₀ := t₀) hbc hx₀ hy₀ t
  have hd_lin : HasDerivAt (fun s ↦ (b - c) * (s - t₀)) (b - c) t := by
    simpa using ((hasDerivAt_id t).sub_const t₀).const_mul (b - c)
  have hd_E :
      HasDerivAt (fun s ↦ Real.exp ((b - c) * (s - t₀)))
        ((b - c) * Real.exp ((b - c) * (t - t₀))) t := by
    simpa [mul_comm] using hd_lin.exp
  have hd_prod := (hd_x.const_mul (y₀ / x₀)).fun_mul hd_E
  rw [← hrel] at hd_prod
  convert hd_prod using 1
  set X := gleissnerSusceptible b c t₀ x₀ y₀ t
  set Y := gleissnerInfected b c t₀ x₀ y₀ t
  set E := Real.exp ((b - c) * (t - t₀))
  have hX_pos : 0 < X := gleissnerSusceptible_pos hx₀ hy₀ t
  have hXY_ne : X + Y ≠ 0 := (add_pos hX_pos (gleissnerInfected_pos hx₀ hy₀ t)).ne'
  have hY_eq : y₀ / x₀ * X * E = Y := by
    have h := congr_fun hrel t
    simpa [X, Y, E] using h.symm
  have hX_ne : X ≠ 0 := hX_pos.ne'
  have hY_div : y₀ / x₀ * E = Y / X := by
    rw [eq_div_iff hX_ne]
    calc
      y₀ / x₀ * E * X = y₀ / x₀ * X * E := by ring
      _ = Y := hY_eq
  calc
    b * X * Y / (X + Y) - c * Y =
        -(y₀ / x₀ * E) * (b * X * Y / (X + Y)) + (b - c) * (y₀ / x₀ * X * E) := by
      rw [hY_div, hY_eq]
      field_simp [hX_ne, hXY_ne]
      ring
    _ = y₀ / x₀ * -(b * X * Y / (X + Y)) * E + y₀ / x₀ * X * ((b - c) * E) := by ring

private lemma hasDerivAt_gleissnerRemoved {b c t₀ x₀ y₀ z₀ : ℝ}
    (hbc : b ≠ c) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (t : ℝ) :
    HasDerivAt (gleissnerRemoved b c t₀ x₀ y₀ z₀)
      (c * gleissnerInfected b c t₀ x₀ y₀ t) t := by
  have hrel :
      gleissnerRemoved b c t₀ x₀ y₀ z₀ =
        fun s ↦ (x₀ + y₀ + z₀) - gleissnerSusceptible b c t₀ x₀ y₀ s -
          gleissnerInfected b c t₀ x₀ y₀ s := by
    ext s
    have hsum := gleissner_sum_eq hbc hx₀ hy₀ t₀ z₀ s
    linarith
  rw [hrel]
  have hd_x := hasDerivAt_gleissnerSusceptible (t₀ := t₀) hbc hx₀ hy₀ t
  have hd_y := hasDerivAt_gleissnerInfected (t₀ := t₀) hbc hx₀ hy₀ t
  convert ((hasDerivAt_const t (x₀ + y₀ + z₀)).sub hd_x).sub hd_y using 1
  ring

/-- Gleissner's closed-form expressions satisfy the autonomous continuous-time SIR system on
`Set.Ici t₀` with initial values `(x₀, y₀, z₀)`, global positivity of susceptible and infected
compartments, non-negativity of the removed compartment on `Set.Ici t₀`, strict decrease of the
susceptible compartment on `Set.Ici t₀`, and conservation of total population `x₀ + y₀ + z₀`. -/
theorem gleissner_isAutonomousContinuousSIRSol {b c t₀ x₀ y₀ z₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hbc : b ≠ c) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hz₀ : 0 ≤ z₀) :
    IsAutonomousContinuousSIRSol b c t₀ (gleissnerSusceptible b c t₀ x₀ y₀)
        (gleissnerInfected b c t₀ x₀ y₀) (gleissnerRemoved b c t₀ x₀ y₀ z₀) ∧
      gleissnerSusceptible b c t₀ x₀ y₀ t₀ = x₀ ∧
      gleissnerInfected b c t₀ x₀ y₀ t₀ = y₀ ∧
      gleissnerRemoved b c t₀ x₀ y₀ z₀ t₀ = z₀ ∧
      (∀ t, 0 < gleissnerSusceptible b c t₀ x₀ y₀ t) ∧
      (∀ t, 0 < gleissnerInfected b c t₀ x₀ y₀ t) ∧
      (∀ t ∈ Set.Ici t₀, 0 ≤ gleissnerRemoved b c t₀ x₀ y₀ z₀ t) ∧
      StrictAntiOn (gleissnerSusceptible b c t₀ x₀ y₀) (Set.Ici t₀) ∧
      ∀ t, gleissnerSusceptible b c t₀ x₀ y₀ t + gleissnerInfected b c t₀ x₀ y₀ t +
        gleissnerRemoved b c t₀ x₀ y₀ z₀ t = x₀ + y₀ + z₀ := by
  have hz_mono : Monotone (gleissnerRemoved b c t₀ x₀ y₀ z₀) :=
    monotone_of_hasDerivAt_nonneg
      (fun s ↦ hasDerivAt_gleissnerRemoved hbc hx₀ hy₀ s)
      (fun s ↦ mul_nonneg hc.le (gleissnerInfected_pos hx₀ hy₀ s).le)
  have hz_nonneg : ∀ t ∈ Set.Ici t₀, 0 ≤ gleissnerRemoved b c t₀ x₀ y₀ z₀ t := by
    intro t ht
    have hle := hz_mono ht
    rw [gleissnerRemoved_init hbc hx₀ hy₀] at hle
    exact hz₀.trans hle
  have hx_anti : StrictAnti (gleissnerSusceptible b c t₀ x₀ y₀) :=
    strictAnti_of_hasDerivAt_neg
      (fun s ↦ hasDerivAt_gleissnerSusceptible hbc hx₀ hy₀ s)
      (fun s ↦ by
        have hx_pos := gleissnerSusceptible_pos (b := b) (c := c) (t₀ := t₀) hx₀ hy₀ s
        have hy_pos := gleissnerInfected_pos (b := b) (c := c) (t₀ := t₀) hx₀ hy₀ s
        have hpos_frac := div_pos (mul_pos (mul_pos hb hx_pos) hy_pos) (add_pos hx_pos hy_pos)
        exact neg_lt_zero.mpr hpos_frac)
  refine ⟨?_, gleissnerSusceptible_init hx₀ hy₀, gleissnerInfected_init hx₀ hy₀,
    gleissnerRemoved_init hbc hx₀ hy₀, gleissnerSusceptible_pos hx₀ hy₀,
    gleissnerInfected_pos hx₀ hy₀, hz_nonneg, hx_anti.strictAntiOn _,
    gleissner_sum_eq hbc hx₀ hy₀ t₀ z₀⟩
  intro t ht
  have hx_pos := gleissnerSusceptible_pos (b := b) (c := c) (t₀ := t₀) hx₀ hy₀ t
  have hy_pos := gleissnerInfected_pos (b := b) (c := c) (t₀ := t₀) hx₀ hy₀ t
  exact ⟨hx_pos.le, hy_pos.le, hz_nonneg t ht, (add_pos hx_pos hy_pos).ne',
    (hasDerivAt_gleissnerSusceptible hbc hx₀ hy₀ t).hasDerivWithinAt,
    (hasDerivAt_gleissnerInfected hbc hx₀ hy₀ t).hasDerivWithinAt,
    (hasDerivAt_gleissnerRemoved hbc hx₀ hy₀ t).hasDerivWithinAt⟩

/-! ### 3. Bohner–Streipert–Torres non-autonomous continuous-time SIR model -/

/-- Solution predicate for the non-autonomous continuous-time SIR differential system on
`Set.Ici t₀` with time-varying rates `b, c : ℝ → ℝ`. -/
def IsNonautonomousContinuousSIRSol (b c : ℝ → ℝ) (t₀ : ℝ) (x y z : ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Ici t₀,
    0 ≤ x t ∧ 0 ≤ y t ∧ 0 ≤ z t ∧ x t + y t ≠ 0 ∧
      HasDerivWithinAt x (-(b t * x t * y t / (x t + y t))) (Set.Ici t₀) t ∧
      HasDerivWithinAt y (b t * x t * y t / (x t + y t) - c t * y t) (Set.Ici t₀) t ∧
      HasDerivWithinAt z (c t * y t) (Set.Ici t₀) t

/-- Definitional unfolding of `IsNonautonomousContinuousSIRSol`. -/
theorem isNonautonomousContinuousSIRSol_def (b c : ℝ → ℝ) (t₀ : ℝ) (x y z : ℝ → ℝ) :
    IsNonautonomousContinuousSIRSol b c t₀ x y z ↔
      ∀ t ∈ Set.Ici t₀,
        0 ≤ x t ∧ 0 ≤ y t ∧ 0 ≤ z t ∧ x t + y t ≠ 0 ∧
          HasDerivWithinAt x (-(b t * x t * y t / (x t + y t))) (Set.Ici t₀) t ∧
          HasDerivWithinAt y (b t * x t * y t / (x t + y t) - c t * y t) (Set.Ici t₀) t ∧
          HasDerivWithinAt z (c t * y t) (Set.Ici t₀) t := by
  rfl

@[simp, grind =]
theorem isNonautonomousContinuousSIRSol_iff {b c : ℝ → ℝ} {t₀ : ℝ} {x y z : ℝ → ℝ} :
    IsNonautonomousContinuousSIRSol b c t₀ x y z ↔
      ∀ t ∈ Set.Ici t₀,
        0 ≤ x t ∧ 0 ≤ y t ∧ 0 ≤ z t ∧ x t + y t ≠ 0 ∧
          HasDerivWithinAt x (-(b t * x t * y t / (x t + y t))) (Set.Ici t₀) t ∧
          HasDerivWithinAt y (b t * x t * y t / (x t + y t) - c t * y t) (Set.Ici t₀) t ∧
          HasDerivWithinAt z (c t * y t) (Set.Ici t₀) t := by
  rfl

/-- Conservation of total population for any solution of the non-autonomous continuous-time SIR
system on `Set.Ici t₀`. -/
theorem nonautonomous_continuous_sir_sum_eq {b c : ℝ → ℝ} {t₀ t : ℝ} {x y z : ℝ → ℝ}
    (h : IsNonautonomousContinuousSIRSol b c t₀ x y z) (ht : t ∈ Set.Ici t₀) :
    x t + y t + z t = x t₀ + y t₀ + z t₀ := by
  refine eq_init_of_hasDerivWithinAt_zero (fun s ↦ x s + y s + z s) (fun s hs ↦ ?_) ht
  rcases h s hs with ⟨_, _, _, _, hdx, hdy, hdz⟩
  convert (hdx.add hdy).add hdz using 1
  ring

/-- Susceptible integral formula for the non-autonomous continuous-time SIR system. -/
noncomputable def nonautoSusceptible (b c : ℝ → ℝ) (t₀ x₀ y₀ t : ℝ) : ℝ :=
  x₀ * Real.exp (-(y₀ / x₀) *
    ∫ s in t₀..t, b s * (y₀ / x₀ + Real.exp (∫ τ in t₀..s, (c τ - b τ)))⁻¹)

/-- Literal printed infected integral formula with inner integrand `c τ - b τ`. -/
noncomputable def nonautoInfectedLiteral (b c : ℝ → ℝ) (t₀ x₀ y₀ t : ℝ) : ℝ :=
  y₀ * Real.exp (∫ s in t₀..t,
    (b s * (1 + y₀ / x₀ * Real.exp (∫ τ in t₀..s, (c τ - b τ)))⁻¹ - c s))

/-- Infected integral formula for the non-autonomous continuous-time SIR system with inner
integrand `b τ - c τ`. -/
noncomputable def nonautoInfected (b c : ℝ → ℝ) (t₀ x₀ y₀ t : ℝ) : ℝ :=
  y₀ * Real.exp (∫ s in t₀..t,
    (b s * (1 + y₀ / x₀ * Real.exp (∫ τ in t₀..s, (b τ - c τ)))⁻¹ - c s))

/-- Removed integral formula for the non-autonomous continuous-time SIR system. -/
noncomputable def nonautoRemoved (b c : ℝ → ℝ) (t₀ x₀ y₀ z₀ t : ℝ) : ℝ :=
  (x₀ + y₀ + z₀) -
    (y₀ * Real.exp (∫ s in t₀..t, (b s - c s)) + x₀) *
      Real.exp (-(y₀ / x₀) *
        ∫ s in t₀..t, b s * (y₀ / x₀ + Real.exp (∫ τ in t₀..s, (c τ - b τ)))⁻¹)

/-- Definitional unfolding of `nonautoSusceptible`. -/
theorem nonautoSusceptible_def (b c : ℝ → ℝ) (t₀ x₀ y₀ t : ℝ) :
    nonautoSusceptible b c t₀ x₀ y₀ t =
      x₀ * Real.exp (-(y₀ / x₀) *
        ∫ s in t₀..t, b s * (y₀ / x₀ + Real.exp (∫ τ in t₀..s, (c τ - b τ)))⁻¹) := by
  rfl

/-- Definitional unfolding of `nonautoInfectedLiteral`. -/
theorem nonautoInfectedLiteral_def (b c : ℝ → ℝ) (t₀ x₀ y₀ t : ℝ) :
    nonautoInfectedLiteral b c t₀ x₀ y₀ t =
      y₀ * Real.exp (∫ s in t₀..t,
        (b s * (1 + y₀ / x₀ * Real.exp (∫ τ in t₀..s, (c τ - b τ)))⁻¹ - c s)) := by
  rfl

/-- Definitional unfolding of `nonautoInfected`. -/
theorem nonautoInfected_def (b c : ℝ → ℝ) (t₀ x₀ y₀ t : ℝ) :
    nonautoInfected b c t₀ x₀ y₀ t =
      y₀ * Real.exp (∫ s in t₀..t,
        (b s * (1 + y₀ / x₀ * Real.exp (∫ τ in t₀..s, (b τ - c τ)))⁻¹ - c s)) := by
  rfl

/-- Definitional unfolding of `nonautoRemoved`. -/
theorem nonautoRemoved_def (b c : ℝ → ℝ) (t₀ x₀ y₀ z₀ t : ℝ) :
    nonautoRemoved b c t₀ x₀ y₀ z₀ t =
      (x₀ + y₀ + z₀) -
        (y₀ * Real.exp (∫ s in t₀..t, (b s - c s)) + x₀) *
          Real.exp (-(y₀ / x₀) *
            ∫ s in t₀..t, b s * (y₀ / x₀ + Real.exp (∫ τ in t₀..s, (c τ - b τ)))⁻¹) := by
  rfl

@[simp]
theorem nonautoSusceptible_init (b c : ℝ → ℝ) (t₀ x₀ y₀ : ℝ) :
    nonautoSusceptible b c t₀ x₀ y₀ t₀ = x₀ := by
  simp [nonautoSusceptible_def]

@[simp]
theorem nonautoInfectedLiteral_init (b c : ℝ → ℝ) (t₀ x₀ y₀ : ℝ) :
    nonautoInfectedLiteral b c t₀ x₀ y₀ t₀ = y₀ := by
  simp [nonautoInfectedLiteral_def]

@[simp]
theorem nonautoInfected_init (b c : ℝ → ℝ) (t₀ x₀ y₀ : ℝ) :
    nonautoInfected b c t₀ x₀ y₀ t₀ = y₀ := by
  simp [nonautoInfected_def]

@[simp]
theorem nonautoRemoved_init (b c : ℝ → ℝ) (t₀ x₀ y₀ z₀ : ℝ) :
    nonautoRemoved b c t₀ x₀ y₀ z₀ t₀ = z₀ := by
  simp [nonautoRemoved_def]
  ring

private lemma integral_sub_swap_eq_neg (b c : ℝ → ℝ) (t₀ s : ℝ) :
    (∫ τ in t₀..s, (c τ - b τ)) = -(∫ τ in t₀..s, (b τ - c τ)) := by
  have hfun : (fun τ ↦ c τ - b τ) = fun τ ↦ -(b τ - c τ) := by ext τ; ring
  rw [hfun, intervalIntegral.integral_neg]

private lemma continuous_inner_integral {f : ℝ → ℝ} (hf : Continuous f) (t₀ : ℝ) :
    Continuous fun s ↦ ∫ τ in t₀..s, f τ :=
  continuous_iff_continuousAt.mpr fun s ↦
    (hf.integral_hasStrictDerivAt t₀ s).hasDerivAt.continuousAt

private lemma nonautoInfected_eq_mul_nonautoSusceptible {b c : ℝ → ℝ}
    (hb : Continuous b) (hc : Continuous c) {t₀ x₀ y₀ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (t : ℝ) :
    nonautoInfected b c t₀ x₀ y₀ t =
      y₀ / x₀ * Real.exp (∫ s in t₀..t, (b s - c s)) * nonautoSusceptible b c t₀ x₀ y₀ t := by
  rw [nonautoInfected_def, nonautoSusceptible_def]
  have hx₀_ne : x₀ ≠ 0 := hx₀.ne'
  set A : ℝ → ℝ := fun s ↦ ∫ τ in t₀..s, (b τ - c τ)
  set B : ℝ → ℝ := fun s ↦ ∫ τ in t₀..s, (c τ - b τ)
  have hAB : ∀ s, B s = -A s := fun s ↦ integral_sub_swap_eq_neg b c t₀ s
  have hB_cont : Continuous B := continuous_inner_integral (hc.sub hb) t₀
  set g₁ : ℝ → ℝ := fun s ↦ b s * (y₀ / x₀ + Real.exp (B s))⁻¹
  set g₂ : ℝ → ℝ := fun s ↦ b s * (1 + y₀ / x₀ * Real.exp (A s))⁻¹ - c s
  have hg₁_cont : Continuous g₁ :=
    hb.mul <| Continuous.inv₀ (continuous_const.add (Real.continuous_exp.comp hB_cont))
      fun s ↦ (by positivity : 0 < y₀ / x₀ + Real.exp (B s)).ne'
  have hpoint : ∀ s, g₂ s = (b s - c s) + -(y₀ / x₀) * g₁ s := by
    intro s
    dsimp [g₁, g₂]
    rw [hAB s, Real.exp_neg]
    have hEA_pos : 0 < Real.exp (A s) := Real.exp_pos _
    have hEA_ne : Real.exp (A s) ≠ 0 := hEA_pos.ne'
    have hden1 : 0 < 1 + y₀ / x₀ * Real.exp (A s) := by positivity
    have hden2 : 0 < y₀ / x₀ + (Real.exp (A s))⁻¹ := by positivity
    field_simp [hEA_ne, hden1.ne', hden2.ne']
    ring
  have hint :
      (∫ s in t₀..t, g₂ s) =
        (∫ s in t₀..t, (b s - c s)) + -(y₀ / x₀) * ∫ s in t₀..t, g₁ s := by
    simp_rw [hpoint]
    have hsub_int : IntervalIntegrable (fun s ↦ b s - c s) MeasureTheory.volume t₀ t :=
      (hb.sub hc).intervalIntegrable t₀ t
    rw [intervalIntegral.integral_add hsub_int ((hg₁_cont.const_mul _).intervalIntegrable t₀ t),
      intervalIntegral.integral_const_mul]
  change y₀ * Real.exp (∫ s in t₀..t, g₂ s) =
    y₀ / x₀ * Real.exp (∫ s in t₀..t, (b s - c s)) *
      (x₀ * Real.exp (-(y₀ / x₀) * ∫ s in t₀..t, g₁ s))
  rw [hint, Real.exp_add]
  field_simp [hx₀_ne]

private lemma nonauto_sum_eq {b c : ℝ → ℝ}
    (hb : Continuous b) (hc : Continuous c) {x₀ y₀ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (t₀ z₀ t : ℝ) :
    nonautoSusceptible b c t₀ x₀ y₀ t + nonautoInfected b c t₀ x₀ y₀ t +
      nonautoRemoved b c t₀ x₀ y₀ z₀ t = x₀ + y₀ + z₀ := by
  have hrel := nonautoInfected_eq_mul_nonautoSusceptible hb hc (t₀ := t₀) hx₀ hy₀ t
  rw [hrel, nonautoRemoved_def, nonautoSusceptible_def]
  have hx₀_ne : x₀ ≠ 0 := hx₀.ne'
  field_simp [hx₀_ne]
  ring

/-- For constant distinct parameters `b ≠ c` and positive initial conditions `0 < x₀`, `0 < y₀`,
the non-autonomous integral formulas coincide identically with Gleissner's closed-form autonomous
trajectories across all `t : ℝ`. -/
theorem nonauto_eq_gleissner_of_const {b c t₀ x₀ y₀ z₀ t : ℝ}
    (hbc : b ≠ c) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) :
    nonautoSusceptible (fun _ ↦ b) (fun _ ↦ c) t₀ x₀ y₀ t =
        gleissnerSusceptible b c t₀ x₀ y₀ t ∧
      nonautoInfected (fun _ ↦ b) (fun _ ↦ c) t₀ x₀ y₀ t =
        gleissnerInfected b c t₀ x₀ y₀ t ∧
      nonautoRemoved (fun _ ↦ b) (fun _ ↦ c) t₀ x₀ y₀ z₀ t =
        gleissnerRemoved b c t₀ x₀ y₀ z₀ t := by
  have hsub : b - c ≠ 0 := sub_ne_zero.mpr hbc
  have hx₀_ne : x₀ ≠ 0 := hx₀.ne'
  set κ := y₀ / x₀
  have hκ_pos : 0 < κ := div_pos hy₀ hx₀
  have hκ_ne : κ ≠ 0 := hκ_pos.ne'
  have hx_eq :
      nonautoSusceptible (fun _ ↦ b) (fun _ ↦ c) t₀ x₀ y₀ t =
        gleissnerSusceptible b c t₀ x₀ y₀ t := by
    rw [nonautoSusceptible_def, gleissnerSusceptible_def]
    have hinner : ∀ s : ℝ, (∫ _τ in t₀..s, (c - b)) = -((b - c) * (s - t₀)) := by
      intro s
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    set G : ℝ → ℝ := fun s ↦ b / (κ * (b - c)) * Real.log (1 + κ * Real.exp ((b - c) * (s - t₀)))
    have hG_deriv : ∀ s : ℝ,
        HasDerivAt G (b * (κ + Real.exp (∫ _τ in t₀..s, (c - b)))⁻¹) s := by
      intro s
      have hu_pos : 0 < 1 + κ * Real.exp ((b - c) * (s - t₀)) := by positivity
      have hd_lin : HasDerivAt (fun u ↦ (b - c) * (u - t₀)) (b - c) s := by
        simpa using ((hasDerivAt_id s).sub_const t₀).const_mul (b - c)
      have hd_exp : HasDerivAt (fun u ↦ Real.exp ((b - c) * (u - t₀)))
          ((b - c) * Real.exp ((b - c) * (s - t₀))) s := by
        simpa [mul_comm] using hd_lin.exp
      have hd_u : HasDerivAt (fun u ↦ 1 + κ * Real.exp ((b - c) * (u - t₀)))
          (κ * ((b - c) * Real.exp ((b - c) * (s - t₀)))) s := by
        simpa using (hd_exp.const_mul κ).const_add 1
      have hd_log := (hd_u.log hu_pos.ne').const_mul (b / (κ * (b - c)))
      convert hd_log using 1
      rw [hinner s, Real.exp_neg]
      have hE_pos : 0 < Real.exp ((b - c) * (s - t₀)) := Real.exp_pos _
      have hden_pos : 0 < κ + (Real.exp ((b - c) * (s - t₀)))⁻¹ := by positivity
      field_simp [hκ_ne, hsub, hu_pos.ne', hE_pos.ne', hden_pos.ne']
      ring
    have hint_cont : Continuous fun s : ℝ ↦ b * (κ + Real.exp (∫ _τ in t₀..s, (c - b)))⁻¹ := by
      refine continuous_const.mul (Continuous.inv₀ ?_ fun s ↦
        (by positivity : 0 < κ + Real.exp (∫ _τ in t₀..s, (c - b))).ne')
      exact continuous_const.add
        (Real.continuous_exp.comp (continuous_inner_integral continuous_const t₀))
    have hint_eq :
        (∫ s in t₀..t, b * (κ + Real.exp (∫ _τ in t₀..s, (c - b)))⁻¹) = G t - G t₀ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hG_deriv s)
        (hint_cont.intervalIntegrable t₀ t)
    change x₀ * Real.exp (-κ * ∫ s in t₀..t, b * (κ + Real.exp (∫ _τ in t₀..s, (c - b)))⁻¹) =
      x₀ * (1 + κ) ^ (b / (b - c)) *
        (1 + κ * Real.exp ((b - c) * (t - t₀))) ^ (-(b / (b - c)))
    rw [hint_eq]
    have hGt₀ : G t₀ = b / (κ * (b - c)) * Real.log (1 + κ) := by
      simp [G]
    have hexp_arg :
        -κ * (G t - G t₀) =
          Real.log (1 + κ) * (b / (b - c)) +
            Real.log (1 + κ * Real.exp ((b - c) * (t - t₀))) * (-(b / (b - c))) := by
      rw [hGt₀]
      dsimp [G]
      field_simp [hκ_ne, hsub]
      ring
    rw [hexp_arg, Real.exp_add, ← Real.rpow_def_of_pos (by positivity : 0 < 1 + κ),
      ← Real.rpow_def_of_pos (by positivity : 0 < 1 + κ * Real.exp ((b - c) * (t - t₀))),
      mul_assoc]
  have hy_eq :
      nonautoInfected (fun _ ↦ b) (fun _ ↦ c) t₀ x₀ y₀ t =
        gleissnerInfected b c t₀ x₀ y₀ t := by
    rw [nonautoInfected_eq_mul_nonautoSusceptible continuous_const continuous_const hx₀ hy₀ t,
      hx_eq, intervalIntegral.integral_const, smul_eq_mul, gleissnerSusceptible_def,
      gleissnerInfected_def, mul_comm (t - t₀) (b - c)]
    field_simp [hx₀_ne]
  have hz_eq :
      nonautoRemoved (fun _ ↦ b) (fun _ ↦ c) t₀ x₀ y₀ z₀ t =
        gleissnerRemoved b c t₀ x₀ y₀ z₀ t := by
    have hsum1 := nonauto_sum_eq (b := fun _ ↦ b) (c := fun _ ↦ c)
      continuous_const continuous_const hx₀ hy₀ t₀ z₀ t
    have hsum2 := gleissner_sum_eq hbc hx₀ hy₀ t₀ z₀ t
    rw [hx_eq, hy_eq] at hsum1
    linarith
  exact ⟨hx_eq, hy_eq, hz_eq⟩

/-- For continuous positive rate functions `b, c` on `Set.Ici t₀` and initial data `0 < x₀`,
`0 < y₀`, `0 ≤ z₀`, the tuple `(nonautoSusceptible, nonautoInfected, nonautoRemoved)` solves the
non-autonomous continuous-time SIR system on `Set.Ici t₀` with initial values `(x₀, y₀, z₀)`,
globally positive susceptible and infected compartments, non-negative removed compartment on
`Set.Ici t₀`, strictly decreasing susceptible compartment on `Set.Ici t₀`, and constant total
population `x₀ + y₀ + z₀`. -/
theorem nonauto_isNonautonomousContinuousSIRSol {b c : ℝ → ℝ} {t₀ x₀ y₀ z₀ : ℝ}
    (hb : Continuous b) (hc : Continuous c)
    (hb_pos : ∀ t ∈ Set.Ici t₀, 0 < b t) (hc_pos : ∀ t ∈ Set.Ici t₀, 0 < c t)
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hz₀ : 0 ≤ z₀) :
    IsNonautonomousContinuousSIRSol b c t₀ (nonautoSusceptible b c t₀ x₀ y₀)
        (nonautoInfected b c t₀ x₀ y₀) (nonautoRemoved b c t₀ x₀ y₀ z₀) ∧
      nonautoSusceptible b c t₀ x₀ y₀ t₀ = x₀ ∧
      nonautoInfected b c t₀ x₀ y₀ t₀ = y₀ ∧
      nonautoRemoved b c t₀ x₀ y₀ z₀ t₀ = z₀ ∧
      (∀ t, 0 < nonautoSusceptible b c t₀ x₀ y₀ t) ∧
      (∀ t, 0 < nonautoInfected b c t₀ x₀ y₀ t) ∧
      (∀ t ∈ Set.Ici t₀, 0 ≤ nonautoRemoved b c t₀ x₀ y₀ z₀ t) ∧
      StrictAntiOn (nonautoSusceptible b c t₀ x₀ y₀) (Set.Ici t₀) ∧
      ∀ t, nonautoSusceptible b c t₀ x₀ y₀ t + nonautoInfected b c t₀ x₀ y₀ t +
        nonautoRemoved b c t₀ x₀ y₀ z₀ t = x₀ + y₀ + z₀ := by
  have hx_pos : ∀ t, 0 < nonautoSusceptible b c t₀ x₀ y₀ t := fun t ↦ by
    rw [nonautoSusceptible_def]; exact mul_pos hx₀ (Real.exp_pos _)
  have hy_pos : ∀ t, 0 < nonautoInfected b c t₀ x₀ y₀ t := fun t ↦ by
    rw [nonautoInfected_def]; exact mul_pos hy₀ (Real.exp_pos _)
  set A : ℝ → ℝ := fun s ↦ ∫ τ in t₀..s, (b τ - c τ)
  set B : ℝ → ℝ := fun s ↦ ∫ τ in t₀..s, (c τ - b τ)
  have hAB : ∀ s, B s = -A s := fun s ↦ integral_sub_swap_eq_neg b c t₀ s
  have hA_cont : Continuous A := continuous_inner_integral (hb.sub hc) t₀
  have hB_cont : Continuous B := continuous_inner_integral (hc.sub hb) t₀
  set g₁ : ℝ → ℝ := fun s ↦ b s * (y₀ / x₀ + Real.exp (B s))⁻¹
  set g₂ : ℝ → ℝ := fun s ↦ b s * (1 + y₀ / x₀ * Real.exp (A s))⁻¹ - c s
  have hg₁_cont : Continuous g₁ :=
    hb.mul <| Continuous.inv₀ (continuous_const.add (Real.continuous_exp.comp hB_cont))
      fun s ↦ (by positivity : 0 < y₀ / x₀ + Real.exp (B s)).ne'
  have hg₂_cont : Continuous g₂ :=
    (hb.mul <| Continuous.inv₀
      (continuous_const.add (continuous_const.mul (Real.continuous_exp.comp hA_cont)))
      fun s ↦ (by positivity : 0 < 1 + y₀ / x₀ * Real.exp (A s)).ne').sub hc
  have hderiv_x : ∀ t,
      HasDerivAt (nonautoSusceptible b c t₀ x₀ y₀)
        (-(b t * nonautoSusceptible b c t₀ x₀ y₀ t * nonautoInfected b c t₀ x₀ y₀ t /
          (nonautoSusceptible b c t₀ x₀ y₀ t + nonautoInfected b c t₀ x₀ y₀ t))) t := by
    intro t
    have hd_int := (hg₁_cont.integral_hasStrictDerivAt t₀ t).hasDerivAt
    have hd_exp :
        HasDerivAt (nonautoSusceptible b c t₀ x₀ y₀)
          (x₀ * (Real.exp (-(y₀ / x₀) * ∫ s in t₀..t, g₁ s) * (-(y₀ / x₀) * g₁ t))) t := by
      have hfun : nonautoSusceptible b c t₀ x₀ y₀ =
          fun u ↦ x₀ * Real.exp (-(y₀ / x₀) * ∫ s in t₀..u, g₁ s) := by
        ext u; rw [nonautoSusceptible_def]
      rw [hfun]
      exact (hd_int.const_mul (-(y₀ / x₀))).exp.const_mul x₀
    convert hd_exp using 1
    have hy_rel := nonautoInfected_eq_mul_nonautoSusceptible hb hc (t₀ := t₀) hx₀ hy₀ t
    set X := nonautoSusceptible b c t₀ x₀ y₀ t
    have hX_pos : 0 < X := hx_pos t
    have hX_ne : X ≠ 0 := hX_pos.ne'
    have hX_def : x₀ * Real.exp (-(y₀ / x₀) * ∫ s in t₀..t, g₁ s) = X := by
      rw [← nonautoSusceptible_def]
    have hrhs_x :
        x₀ * (Real.exp (-(y₀ / x₀) * ∫ s in t₀..t, g₁ s) * (-(y₀ / x₀) * g₁ t)) =
          X * (-(y₀ / x₀) * g₁ t) := by
      rw [← mul_assoc, hX_def]
    rw [hy_rel, hrhs_x]
    change -(b t * X * (y₀ / x₀ * Real.exp (A t) * X) / (X + y₀ / x₀ * Real.exp (A t) * X)) =
      X * (-(y₀ / x₀) * (b t * (y₀ / x₀ + Real.exp (B t))⁻¹))
    rw [hAB t, Real.exp_neg]
    have hEA_pos : 0 < Real.exp (A t) := Real.exp_pos _
    have hden1 : 0 < 1 + y₀ / x₀ * Real.exp (A t) := by positivity
    have hden2 : 0 < y₀ / x₀ + (Real.exp (A t))⁻¹ := by positivity
    field_simp [hX_ne, hEA_pos.ne', hden1.ne', hden2.ne']
    ring
  have hderiv_y : ∀ t,
      HasDerivAt (nonautoInfected b c t₀ x₀ y₀)
        (b t * nonautoSusceptible b c t₀ x₀ y₀ t * nonautoInfected b c t₀ x₀ y₀ t /
          (nonautoSusceptible b c t₀ x₀ y₀ t + nonautoInfected b c t₀ x₀ y₀ t) -
          c t * nonautoInfected b c t₀ x₀ y₀ t) t := by
    intro t
    have hd_int := (hg₂_cont.integral_hasStrictDerivAt t₀ t).hasDerivAt
    have hd_exp :
        HasDerivAt (nonautoInfected b c t₀ x₀ y₀)
          (y₀ * (Real.exp (∫ s in t₀..t, g₂ s) * g₂ t)) t := by
      have hfun : nonautoInfected b c t₀ x₀ y₀ = fun u ↦ y₀ * Real.exp (∫ s in t₀..u, g₂ s) := by
        ext u; rw [nonautoInfected_def]
      rw [hfun]
      exact hd_int.exp.const_mul y₀
    convert hd_exp using 1
    have hy_rel := nonautoInfected_eq_mul_nonautoSusceptible hb hc (t₀ := t₀) hx₀ hy₀ t
    set X := nonautoSusceptible b c t₀ x₀ y₀ t
    set Y := nonautoInfected b c t₀ x₀ y₀ t
    have hX_pos : 0 < X := hx_pos t
    have hX_ne : X ≠ 0 := hX_pos.ne'
    have hY_def : y₀ * Real.exp (∫ s in t₀..t, g₂ s) = Y := by
      rw [← nonautoInfected_def]
    rw [← mul_assoc, hY_def]
    have hXY : X + Y = X * (1 + y₀ / x₀ * Real.exp (A t)) := by
      change X + Y = X * (1 + y₀ / x₀ * Real.exp (∫ s in t₀..t, (b s - c s)))
      rw [hy_rel]
      ring
    rw [hXY]
    dsimp [g₂]
    have hden1 : 0 < 1 + y₀ / x₀ * Real.exp (A t) := by positivity
    field_simp [hX_ne, hden1.ne']
  have hderiv_z : ∀ t,
      HasDerivAt (nonautoRemoved b c t₀ x₀ y₀ z₀)
        (c t * nonautoInfected b c t₀ x₀ y₀ t) t := by
    intro t
    have hz_rel :
        nonautoRemoved b c t₀ x₀ y₀ z₀ =
          fun s ↦ (x₀ + y₀ + z₀) - nonautoSusceptible b c t₀ x₀ y₀ s -
            nonautoInfected b c t₀ x₀ y₀ s := by
      ext s
      have hsum := nonauto_sum_eq hb hc hx₀ hy₀ t₀ z₀ s
      linarith
    rw [hz_rel]
    convert ((hasDerivAt_const t (x₀ + y₀ + z₀)).sub (hderiv_x t)).sub (hderiv_y t) using 1
    ring
  have hz_cont : Continuous (nonautoRemoved b c t₀ x₀ y₀ z₀) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hderiv_z t).continuousAt
  have hz_mono : MonotoneOn (nonautoRemoved b c t₀ x₀ y₀ z₀) (Set.Ici t₀) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici t₀) hz_cont.continuousOn
      (fun s _ ↦ (hderiv_z s).hasDerivWithinAt)
      (fun s hs ↦ mul_nonneg (hc_pos s (interior_subset hs)).le (hy_pos s).le)
  have hz_nonneg : ∀ t ∈ Set.Ici t₀, 0 ≤ nonautoRemoved b c t₀ x₀ y₀ z₀ t := by
    intro t ht
    have ht₀ : t₀ ∈ Set.Ici t₀ := Set.mem_Ici.mpr le_rfl
    have hle := hz_mono ht₀ ht ht
    rw [nonautoRemoved_init] at hle
    exact hz₀.trans hle
  have hx_cont : Continuous (nonautoSusceptible b c t₀ x₀ y₀) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hderiv_x t).continuousAt
  have hx_anti : StrictAntiOn (nonautoSusceptible b c t₀ x₀ y₀) (Set.Ici t₀) :=
    strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici t₀) hx_cont.continuousOn
      (fun s _ ↦ (hderiv_x s).hasDerivWithinAt)
      (fun s hs ↦ by
        have hbs := hb_pos s (interior_subset hs)
        exact neg_lt_zero.mpr
          (div_pos (mul_pos (mul_pos hbs (hx_pos s)) (hy_pos s)) (add_pos (hx_pos s) (hy_pos s))))
  refine ⟨?_, nonautoSusceptible_init b c t₀ x₀ y₀, nonautoInfected_init b c t₀ x₀ y₀,
    nonautoRemoved_init b c t₀ x₀ y₀ z₀, hx_pos, hy_pos, hz_nonneg, hx_anti,
    nonauto_sum_eq hb hc hx₀ hy₀ t₀ z₀⟩
  intro t ht
  exact ⟨(hx_pos t).le, (hy_pos t).le, hz_nonneg t ht, (add_pos (hx_pos t) (hy_pos t)).ne',
    (hderiv_x t).hasDerivWithinAt, (hderiv_y t).hasDerivWithinAt, (hderiv_z t).hasDerivWithinAt⟩

/-- Counterexample for the literal inner integrand `c τ - b τ` in `nonautoInfectedLiteral`:
with `b ≡ 2`, `c ≡ 1`, `t₀ = 0`, `x₀ = 1`, `y₀ = 1`, `z₀ = 0`, all positivity and distinctness
assumptions hold, yet `nonautoInfectedLiteral b c t₀ x₀ y₀ 1 ≠ gleissnerInfected 2 1 t₀ x₀ y₀ 1`
and `(nonautoSusceptible, nonautoInfectedLiteral, nonautoRemoved)` does not solve the autonomous
continuous-time SIR system on `Set.Ici t₀`. -/
theorem nonautoInfectedLiteral_counterexample :
    let b : ℝ → ℝ := fun _ ↦ 2
    let c : ℝ → ℝ := fun _ ↦ 1
    let t₀ : ℝ := 0
    let x₀ : ℝ := 1
    let y₀ : ℝ := 1
    let z₀ : ℝ := 0
    (∀ t, 0 < b t ∧ 0 < c t) ∧ b 0 ≠ c 0 ∧ 0 ≤ t₀ ∧ 0 < x₀ ∧ 0 < y₀ ∧ 0 ≤ z₀ ∧
      nonautoInfectedLiteral b c t₀ x₀ y₀ 1 ≠ gleissnerInfected 2 1 t₀ x₀ y₀ 1 ∧
      ¬ IsAutonomousContinuousSIRSol 2 1 t₀
          (nonautoSusceptible b c t₀ x₀ y₀)
          (nonautoInfectedLiteral b c t₀ x₀ y₀)
          (nonautoRemoved b c t₀ x₀ y₀ z₀) := by
  dsimp only
  have hbc : (2 : ℝ) ≠ 1 := by norm_num
  have hx₀ : (0 : ℝ) < 1 := by norm_num
  have hgleiss :=
    (nonauto_eq_gleissner_of_const (b := 2) (c := 1) (t₀ := 0) (x₀ := 1) (y₀ := 1) (z₀ := 0)
      (t := 1) hbc hx₀ hx₀).2.1
  set f_rep : ℝ → ℝ := fun s ↦ 2 * (1 + Real.exp s)⁻¹ - 1
  set f_lit : ℝ → ℝ := fun s ↦ 2 * (1 + Real.exp (-s))⁻¹ - 1
  have hrep_eq :
      nonautoInfected (fun _ ↦ 2) (fun _ ↦ 1) 0 1 1 1 = Real.exp (∫ s in (0 : ℝ)..1, f_rep s) := by
    rw [nonautoInfected_def, one_mul]
    congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    dsimp [f_rep]
    have hs : (s - 0) * (2 - 1 : ℝ) = s := by ring
    rw [hs, div_one, one_mul]
  have hlit_eq :
      nonautoInfectedLiteral (fun _ ↦ 2) (fun _ ↦ 1) 0 1 1 1 =
        Real.exp (∫ s in (0 : ℝ)..1, f_lit s) := by
    rw [nonautoInfectedLiteral_def, one_mul]
    congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    dsimp [f_lit]
    have hs : (s - 0) * (1 - 2 : ℝ) = -s := by ring
    rw [hs, div_one, one_mul]
  have hf_rep_cont : Continuous f_rep :=
    (continuous_const.mul <| Continuous.inv₀ (continuous_const.add Real.continuous_exp)
      fun s ↦ (by positivity : 0 < 1 + Real.exp s).ne').sub continuous_const
  have hf_lit_cont : Continuous f_lit :=
    (continuous_const.mul <| Continuous.inv₀
      (continuous_const.add (Real.continuous_exp.comp continuous_neg))
      fun s ↦ (by positivity : 0 < 1 + Real.exp (-s)).ne').sub continuous_const
  have hint_lt : (∫ s in (0 : ℝ)..1, f_rep s) < ∫ s in (0 : ℝ)..1, f_lit s := by
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      zero_lt_one hf_rep_cont.continuousOn hf_lit_cont.continuousOn ?_ ⟨1, ?_, ?_⟩
    · intro s hs
      dsimp [f_rep, f_lit]
      have hns : -s ≤ s := by linarith [hs.1]
      have hexp : Real.exp (-s) ≤ Real.exp s := Real.exp_le_exp.mpr hns
      have hinv : (1 + Real.exp s)⁻¹ ≤ (1 + Real.exp (-s))⁻¹ :=
        inv_anti₀ (by positivity) (by linarith)
      linarith
    · exact ⟨zero_le_one, le_rfl⟩
    · dsimp [f_rep, f_lit]
      have hexp : Real.exp (-1 : ℝ) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
      have hinv : (1 + Real.exp (1 : ℝ))⁻¹ < (1 + Real.exp (-1 : ℝ))⁻¹ :=
        inv_strictAnti₀ (by positivity) (by linarith)
      linarith
  have hy_lt :
      nonautoInfected (fun _ ↦ 2) (fun _ ↦ 1) 0 1 1 1 <
        nonautoInfectedLiteral (fun _ ↦ 2) (fun _ ↦ 1) 0 1 1 1 := by
    rw [hrep_eq, hlit_eq]
    exact Real.exp_lt_exp.mpr hint_lt
  have hne_gleiss :
      nonautoInfectedLiteral (fun _ ↦ 2) (fun _ ↦ 1) 0 1 1 1 ≠ gleissnerInfected 2 1 0 1 1 1 := by
    rw [← hgleiss]
    exact hy_lt.ne'
  refine ⟨fun _ ↦ by norm_num, by norm_num, le_rfl, by norm_num, by norm_num, le_rfl,
    hne_gleiss, ?_⟩
  intro hsol
  have hsum_lit := autonomous_continuous_sir_sum_eq hsol (by norm_num : (1 : ℝ) ∈ Set.Ici 0)
  rw [nonautoSusceptible_init, nonautoInfectedLiteral_init, nonautoRemoved_init] at hsum_lit
  have hsum_rep :=
    nonauto_sum_eq (b := fun _ ↦ 2) (c := fun _ ↦ 1)
      continuous_const continuous_const hx₀ hx₀ 0 0 1
  linarith [hy_lt]

/-! ### 4. Bohner–Streipert–Torres discrete-time SIR system and negativity analysis -/

/-- Unit-step discrete time domain `ℤ_{t₀} = {t₀ + n | n ∈ ℕ}`. -/
def discreteTimeGrid (t₀ : ℝ) : Set ℝ :=
  Set.range fun n : ℕ ↦ t₀ + (n : ℝ)

/-- Definitional unfolding of `discreteTimeGrid`. -/
theorem discreteTimeGrid_def (t₀ : ℝ) :
    discreteTimeGrid t₀ = Set.range fun n : ℕ ↦ t₀ + (n : ℝ) := by
  rfl

@[simp, grind =]
theorem mem_discreteTimeGrid_iff {t₀ t : ℝ} :
    t ∈ discreteTimeGrid t₀ ↔ ∃ n : ℕ, t₀ + (n : ℝ) = t := by
  rfl

/-- The initial time `t₀` belongs to `discreteTimeGrid t₀`. -/
theorem self_mem_discreteTimeGrid (t₀ : ℝ) : t₀ ∈ discreteTimeGrid t₀ :=
  ⟨0, by simp⟩

/-- Stepping forward by `1` preserves membership in `discreteTimeGrid t₀`. -/
theorem add_one_mem_discreteTimeGrid {t₀ t : ℝ} (ht : t ∈ discreteTimeGrid t₀) :
    t + 1 ∈ discreteTimeGrid t₀ := by
  rw [mem_discreteTimeGrid_iff] at ht ⊢
  rcases ht with ⟨n, rfl⟩
  exact ⟨n + 1, by push_cast; ring⟩

/-- Solution predicate for the Bohner–Streipert–Torres implicit discrete-time SIR system on
`discreteTimeGrid t₀` with explicit nonzero-denominator condition `x t + y t ≠ 0`. -/
def IsPriorDiscreteSIRSol (b c : ℝ → ℝ) (t₀ : ℝ) (x y z : ℝ → ℝ) : Prop :=
  ∀ t ∈ discreteTimeGrid t₀,
    x t + y t ≠ 0 ∧
      x (t + 1) = x t - b t * x t * y (t + 1) / (x t + y t) ∧
      y (t + 1) = y t + b t * x t * y (t + 1) / (x t + y t) - c t * y (t + 1) ∧
      z (t + 1) = z t + c t * y (t + 1)

/-- Definitional unfolding of `IsPriorDiscreteSIRSol`. -/
theorem isPriorDiscreteSIRSol_def (b c : ℝ → ℝ) (t₀ : ℝ) (x y z : ℝ → ℝ) :
    IsPriorDiscreteSIRSol b c t₀ x y z ↔
      ∀ t ∈ discreteTimeGrid t₀,
        x t + y t ≠ 0 ∧
          x (t + 1) = x t - b t * x t * y (t + 1) / (x t + y t) ∧
          y (t + 1) = y t + b t * x t * y (t + 1) / (x t + y t) - c t * y (t + 1) ∧
          z (t + 1) = z t + c t * y (t + 1) := by
  rfl

@[simp, grind =]
theorem isPriorDiscreteSIRSol_iff {b c : ℝ → ℝ} {t₀ : ℝ} {x y z : ℝ → ℝ} :
    IsPriorDiscreteSIRSol b c t₀ x y z ↔
      ∀ t ∈ discreteTimeGrid t₀,
        x t + y t ≠ 0 ∧
          x (t + 1) = x t - b t * x t * y (t + 1) / (x t + y t) ∧
          y (t + 1) = y t + b t * x t * y (t + 1) / (x t + y t) - c t * y (t + 1) ∧
          z (t + 1) = z t + c t * y (t + 1) := by
  rfl

/-- Total population `x t + y t + z t` is conserved across `discreteTimeGrid t₀` for every
solution of `IsPriorDiscreteSIRSol`. -/
theorem priorDiscrete_sum_eq {b c : ℝ → ℝ} {t₀ t : ℝ} {x y z : ℝ → ℝ}
    (hsol : IsPriorDiscreteSIRSol b c t₀ x y z) (ht : t ∈ discreteTimeGrid t₀) :
    x t + y t + z t = x t₀ + y t₀ + z t₀ := by
  rw [mem_discreteTimeGrid_iff] at ht
  rcases ht with ⟨n, rfl⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have hgrid : t₀ + (n : ℝ) ∈ discreteTimeGrid t₀ := mem_discreteTimeGrid_iff.mpr ⟨n, rfl⟩
    rcases hsol (t₀ + (n : ℝ)) hgrid with ⟨_, hx1, hy1, hz1⟩
    have hstep : t₀ + ((n + 1 : ℕ) : ℝ) = t₀ + (n : ℝ) + 1 := by push_cast; ring
    rw [hstep]
    linarith [hx1, hy1, hz1, ih]

private lemma priorDiscrete_infected_mul_denom {b c : ℝ → ℝ} {t₀ t : ℝ} {x y z : ℝ → ℝ}
    (hsol : IsPriorDiscreteSIRSol b c t₀ x y z) (ht : t ∈ discreteTimeGrid t₀) :
    y (t + 1) * ((1 + c t) * (x t + y t) - b t * x t) = y t * (x t + y t) := by
  rcases hsol t ht with ⟨hxy, _, hy1, _⟩
  have hmul : y (t + 1) * (x t + y t) =
      (y t + b t * x t * y (t + 1) / (x t + y t) - c t * y (t + 1)) * (x t + y t) := by
    rw [← hy1]
  have hclear :
      (y t + b t * x t * y (t + 1) / (x t + y t) - c t * y (t + 1)) * (x t + y t) =
        y t * (x t + y t) + b t * x t * y (t + 1) - c t * y (t + 1) * (x t + y t) := by
    field_simp [hxy]
  linarith [hmul, hclear]

/-- Explicit one-step formula for the infected compartment `y (t + 1)` in the prior discrete-time
SIR system when `(1 + c t) * (x t + y t) - b t * x t ≠ 0`. -/
theorem priorDiscrete_infected_add_one {b c : ℝ → ℝ} {t₀ t : ℝ} {x y z : ℝ → ℝ}
    (hsol : IsPriorDiscreteSIRSol b c t₀ x y z) (ht : t ∈ discreteTimeGrid t₀)
    (hden : (1 + c t) * (x t + y t) - b t * x t ≠ 0) :
    y (t + 1) = y t * (x t + y t) / ((1 + c t) * (x t + y t) - b t * x t) := by
  have hmul := priorDiscrete_infected_mul_denom hsol ht
  exact eq_div_of_mul_eq hden hmul

/-- Explicit one-step formula for the susceptible compartment `x (t + 1)` in the prior
discrete-time SIR system when `(1 + c t) * (x t + y t) - b t * x t ≠ 0`. -/
theorem priorDiscrete_susceptible_add_one {b c : ℝ → ℝ} {t₀ t : ℝ} {x y z : ℝ → ℝ}
    (hsol : IsPriorDiscreteSIRSol b c t₀ x y z) (ht : t ∈ discreteTimeGrid t₀)
    (hden : (1 + c t) * (x t + y t) - b t * x t ≠ 0) :
    x (t + 1) = x t - b t * x t * y t / ((1 + c t) * (x t + y t) - b t * x t) := by
  rcases hsol t ht with ⟨hxy, hx1, _, _⟩
  rw [hx1, priorDiscrete_infected_add_one hsol ht hden]
  field_simp [hxy, hden]

private lemma priorDiscrete_susceptible_add_one_factored {b c : ℝ → ℝ} {t₀ t : ℝ} {x y z : ℝ → ℝ}
    (hsol : IsPriorDiscreteSIRSol b c t₀ x y z) (ht : t ∈ discreteTimeGrid t₀)
    (hden : (1 + c t) * (x t + y t) - b t * x t ≠ 0) :
    x (t + 1) =
      x t * (x t + y t) * (1 + c t - b t) / ((1 + c t) * (x t + y t) - b t * x t) := by
  rw [priorDiscrete_susceptible_add_one hsol ht hden, eq_div_iff hden, sub_mul,
    div_mul_cancel₀ _ hden]
  ring

private noncomputable def priorDiscreteSeq (b c : ℝ → ℝ) (t₀ x₀ y₀ z₀ : ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => (x₀, y₀, z₀)
  | n + 1 =>
    let cur := priorDiscreteSeq b c t₀ x₀ y₀ z₀ n
    let tn := t₀ + (n : ℝ)
    let den := (1 + c tn) * (cur.1 + cur.2.1) - b tn * cur.1
    let yn1 := cur.2.1 * (cur.1 + cur.2.1) / den
    let xn1 := cur.1 - b tn * cur.1 * yn1 / (cur.1 + cur.2.1)
    let zn1 := cur.2.2 + c tn * yn1
    (xn1, yn1, zn1)

private lemma isPriorDiscreteSIRSol_of_seq {b c : ℝ → ℝ} {t₀ x₀ y₀ z₀ : ℝ}
    (hvalid : ∀ n : ℕ,
      let cur := priorDiscreteSeq b c t₀ x₀ y₀ z₀ n
      cur.1 + cur.2.1 ≠ 0 ∧
        (1 + c (t₀ + (n : ℝ))) * (cur.1 + cur.2.1) - b (t₀ + (n : ℝ)) * cur.1 ≠ 0) :
    let x : ℝ → ℝ := fun t ↦ (priorDiscreteSeq b c t₀ x₀ y₀ z₀ ⌊t - t₀⌋₊).1
    let y : ℝ → ℝ := fun t ↦ (priorDiscreteSeq b c t₀ x₀ y₀ z₀ ⌊t - t₀⌋₊).2.1
    let z : ℝ → ℝ := fun t ↦ (priorDiscreteSeq b c t₀ x₀ y₀ z₀ ⌊t - t₀⌋₊).2.2
    IsPriorDiscreteSIRSol b c t₀ x y z ∧ x t₀ = x₀ ∧ y t₀ = y₀ ∧ z t₀ = z₀ := by
  dsimp only
  refine ⟨?_, by simp [priorDiscreteSeq], by simp [priorDiscreteSeq], by simp [priorDiscreteSeq]⟩
  intro t ht
  rw [mem_discreteTimeGrid_iff] at ht
  rcases ht with ⟨n, rfl⟩
  dsimp only
  have hfloor0 : ⌊t₀ + (n : ℝ) - t₀⌋₊ = n := by simp
  have hfloor1 : ⌊t₀ + (n : ℝ) + 1 - t₀⌋₊ = n + 1 := by
    have h1 : t₀ + (n : ℝ) + 1 - t₀ = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [h1, Nat.floor_natCast]
  rw [hfloor0, hfloor1]
  rcases hvalid n with ⟨hxy, hden⟩
  set cur := priorDiscreteSeq b c t₀ x₀ y₀ z₀ n
  set tn := t₀ + (n : ℝ)
  set den := (1 + c tn) * (cur.1 + cur.2.1) - b tn * cur.1
  set yn1 := cur.2.1 * (cur.1 + cur.2.1) / den
  refine ⟨hxy, rfl, ?_, rfl⟩
  change yn1 = cur.2.1 + b tn * cur.1 * yn1 / (cur.1 + cur.2.1) - c tn * yn1
  have hyn1_mul : yn1 * den = cur.2.1 * (cur.1 + cur.2.1) := div_mul_cancel₀ _ hden
  have hrhs :
      (cur.2.1 + b tn * cur.1 * yn1 / (cur.1 + cur.2.1) - c tn * yn1) * (cur.1 + cur.2.1) =
        yn1 * (cur.1 + cur.2.1) := by
    have hclear :
        (cur.2.1 + b tn * cur.1 * yn1 / (cur.1 + cur.2.1) - c tn * yn1) * (cur.1 + cur.2.1) =
          cur.2.1 * (cur.1 + cur.2.1) + b tn * cur.1 * yn1 - c tn * yn1 * (cur.1 + cur.2.1) := by
      field_simp [hxy]
    rw [hclear, ← hyn1_mul]
    dsimp [den]
    ring
  exact (mul_left_inj' hxy).mp hrhs.symm

/-- In the numerical example `b ≡ 3 / 2`, `c ≡ 1 / 10`, `t₀ = 0`, `x₀ = 3 / 5`, `y₀ = 2 / 5`,
`z₀ = 0`, a global solution on `discreteTimeGrid 0` exists and every solution satisfies
`x 1 = -6 / 5`, `y 1 = 2`, `z 1 = 1 / 5`, and `x 1 < 0`. -/
theorem priorDiscrete_example_x_one_eq :
    (∃ x y z : ℝ → ℝ,
      IsPriorDiscreteSIRSol (fun _ ↦ 3 / 2) (fun _ ↦ 1 / 10) 0 x y z ∧
        x 0 = 3 / 5 ∧ y 0 = 2 / 5 ∧ z 0 = 0) ∧
    ∀ x y z : ℝ → ℝ,
      IsPriorDiscreteSIRSol (fun _ ↦ 3 / 2) (fun _ ↦ 1 / 10) 0 x y z →
      x 0 = 3 / 5 → y 0 = 2 / 5 → z 0 = 0 →
      x 1 = -6 / 5 ∧ y 1 = 2 ∧ z 1 = 1 / 5 ∧ x 1 < 0 := by
  constructor
  · set b : ℝ → ℝ := fun _ ↦ 3 / 2
    set c : ℝ → ℝ := fun _ ↦ 1 / 10
    have hinv : ∀ k : ℕ,
        let cur := priorDiscreteSeq b c 0 (3 / 5) (2 / 5) 0 (k + 1)
        0 < cur.2.1 ∧ |cur.1| ≤ 3 / 5 * cur.2.1 := by
      intro k
      induction k with
      | zero =>
        simp only [priorDiscreteSeq, b, c]
        norm_num
      | succ k ih =>
        rcases ih with ⟨hy_pos, hx_abs⟩
        rcases abs_le.mp hx_abs with ⟨hx_lo, hx_hi⟩
        set cur := priorDiscreteSeq b c 0 (3 / 5) (2 / 5) 0 (k + 1)
        have hxy_pos : 0 < cur.1 + cur.2.1 := by linarith
        have hden_pos : 0 < (1 + 1 / 10 : ℝ) * (cur.1 + cur.2.1) - 3 / 2 * cur.1 := by linarith
        set den := (1 + 1 / 10 : ℝ) * (cur.1 + cur.2.1) - 3 / 2 * cur.1
        set yn1 := cur.2.1 * (cur.1 + cur.2.1) / den
        set xn1 := cur.1 - 3 / 2 * cur.1 * yn1 / (cur.1 + cur.2.1)
        change 0 < yn1 ∧ |xn1| ≤ 3 / 5 * yn1
        have hyn1_pos : 0 < yn1 := div_pos (mul_pos hy_pos hxy_pos) hden_pos
        have hxn1_eq : xn1 = -(2 / 5) * cur.1 * (cur.1 + cur.2.1) / den := by
          dsimp [xn1, yn1]
          have h1 : 3 / 2 * cur.1 * (cur.2.1 * (cur.1 + cur.2.1) / den) / (cur.1 + cur.2.1) =
              3 / 2 * cur.1 * cur.2.1 / den := by
            field_simp [hxy_pos.ne', hden_pos.ne']
          rw [h1, eq_div_iff hden_pos.ne', sub_mul, div_mul_cancel₀ _ hden_pos.ne']
          dsimp [den]
          ring
        refine ⟨hyn1_pos, ?_⟩
        rw [hxn1_eq, abs_div, abs_mul, abs_mul, abs_of_pos hxy_pos, abs_of_pos hden_pos]
        have hnum : |(-(2 / 5 : ℝ))| * |cur.1| ≤ 3 / 5 * cur.2.1 := by
          have habs25 : |(-(2 / 5 : ℝ))| = 2 / 5 := by norm_num
          rw [habs25]
          linarith [abs_nonneg cur.1]
        calc
          |(-(2 / 5 : ℝ))| * |cur.1| * (cur.1 + cur.2.1) / den
            ≤ (3 / 5 * cur.2.1) * (cur.1 + cur.2.1) / den := by gcongr
          _ = 3 / 5 * yn1 := by dsimp [yn1]; ring
    have hvalid : ∀ n : ℕ,
        let cur := priorDiscreteSeq b c 0 (3 / 5) (2 / 5) 0 n
        cur.1 + cur.2.1 ≠ 0 ∧
          (1 + c (0 + (n : ℝ))) * (cur.1 + cur.2.1) - b (0 + (n : ℝ)) * cur.1 ≠ 0 := by
      intro n
      cases n with
      | zero =>
        simp only [priorDiscreteSeq, b, c]
        norm_num
      | succ k =>
        rcases hinv k with ⟨hy_pos, hx_abs⟩
        rcases abs_le.mp hx_abs with ⟨hx_lo, hx_hi⟩
        dsimp only
        change _ ∧ (1 + (1 / 10 : ℝ)) * _ - (3 / 2 : ℝ) * _ ≠ 0
        constructor <;> linarith
    have hsol := isPriorDiscreteSIRSol_of_seq hvalid
    exact ⟨_, _, _, hsol⟩
  · intro x y z hsol hx0 hy0 hz0
    have h0 : (0 : ℝ) ∈ discreteTimeGrid 0 := self_mem_discreteTimeGrid 0
    have hden : (1 + (1 / 10 : ℝ)) * (x 0 + y 0) - 3 / 2 * x 0 ≠ 0 := by
      rw [hx0, hy0]; norm_num
    have hx1 := priorDiscrete_susceptible_add_one hsol h0 hden
    have hy1 := priorDiscrete_infected_add_one hsol h0 hden
    have hz1 := (hsol 0 h0).2.2.2
    rw [zero_add, hx0, hy0] at hx1 hy1
    rw [zero_add, hz0] at hz1
    have hx1_val : x 1 = -6 / 5 := by linarith [hx1]
    have hy1_val : y 1 = 2 := by linarith [hy1]
    have hz1_val : z 1 = 1 / 5 := by linarith [hz1, hy1_val]
    exact ⟨hx1_val, hy1_val, hz1_val, by linarith⟩

/-- Counterexample refuting both existential and universal readings of the unqualified discrete
negativity claim: for `t₀ = 0`, `x₀ = 1`, `y₀ = 1 / 10`, `z₀ = 0`, `b ≡ 5`, and `c ≡ 1`, all
assumptions (`0 ≤ t₀`, `0 < x₀`, `0 < y₀`, `0 ≤ z₀`, and `∀ t, 0 < b t ∧ 0 < c t ∧ 1 + c t < b t`)
hold, a global solution on `discreteTimeGrid t₀` exists with `0 < x τ` for all `τ`, and in fact
every solution with those initial conditions satisfies `0 < x' τ` across `discreteTimeGrid t₀`. -/
theorem priorDiscrete_prop1_counterexample :
    let t₀ : ℝ := 0
    let x₀ : ℝ := 1
    let y₀ : ℝ := 1 / 10
    let z₀ : ℝ := 0
    let b : ℝ → ℝ := fun _ ↦ 5
    let c : ℝ → ℝ := fun _ ↦ 1
    (0 ≤ t₀ ∧ 0 < x₀ ∧ 0 < y₀ ∧ 0 ≤ z₀ ∧ ∀ t, 0 < b t ∧ 0 < c t ∧ 1 + c t < b t) ∧
      (∃ x y z : ℝ → ℝ,
        IsPriorDiscreteSIRSol b c t₀ x y z ∧
          x t₀ = x₀ ∧ y t₀ = y₀ ∧ z t₀ = z₀ ∧
          (∀ τ ∈ discreteTimeGrid t₀, 0 < x τ) ∧
          ¬ ∃ τ ∈ discreteTimeGrid t₀, t₀ < τ ∧ x τ < 0) ∧
      ∀ x' y' z' : ℝ → ℝ,
        IsPriorDiscreteSIRSol b c t₀ x' y' z' →
        x' t₀ = x₀ → y' t₀ = y₀ → z' t₀ = z₀ →
        ∀ τ ∈ discreteTimeGrid t₀, 0 < x' τ := by
  dsimp only
  set b : ℝ → ℝ := fun _ ↦ 5
  set c : ℝ → ℝ := fun _ ↦ 1
  have hall_sols :
      ∀ x' y' z' : ℝ → ℝ,
        IsPriorDiscreteSIRSol b c 0 x' y' z' →
        x' 0 = 1 → y' 0 = 1 / 10 →
        ∀ n : ℕ, 0 < x' (0 + (n : ℝ)) ∧ |y' (0 + (n : ℝ))| ≤ 1 / 10 * x' (0 + (n : ℝ)) := by
    intro x' y' z' hsol hx0 hy0 n
    induction n with
    | zero =>
      simp [hx0, hy0]
    | succ n ih =>
      rcases ih with ⟨hx_pos, hy_abs⟩
      rcases abs_le.mp hy_abs with ⟨hy_lo, hy_hi⟩
      set tn : ℝ := 0 + (n : ℝ)
      have hgrid : tn ∈ discreteTimeGrid 0 := mem_discreteTimeGrid_iff.mpr ⟨n, rfl⟩
      have hxy_pos : 0 < x' tn + y' tn := by linarith
      have hden_neg : (1 + c tn) * (x' tn + y' tn) - b tn * x' tn < 0 := by
        dsimp [b, c]; linarith
      have hx1 := priorDiscrete_susceptible_add_one_factored hsol hgrid hden_neg.ne
      have hy1 := priorDiscrete_infected_add_one hsol hgrid hden_neg.ne
      have hstep : (0 : ℝ) + ((n + 1 : ℕ) : ℝ) = tn + 1 := by
        dsimp [tn]; push_cast; ring
      rw [hstep]
      set den := (1 + c tn) * (x' tn + y' tn) - b tn * x' tn
      have hneg_den_pos : 0 < -den := neg_pos.mpr hden_neg
      have hx1_pos_form : x' (tn + 1) = 3 * x' tn * (x' tn + y' tn) / (-den) := by
        rw [hx1, div_eq_div_iff hden_neg.ne hneg_den_pos.ne']
        dsimp [b, c]
        ring
      have hx1_pos : 0 < x' (tn + 1) := by
        rw [hx1_pos_form]
        positivity
      refine ⟨hx1_pos, ?_⟩
      have hy1_abs : |y' (tn + 1)| = |y' tn| * (x' tn + y' tn) / (-den) := by
        rw [hy1, abs_div, abs_mul, abs_of_pos hxy_pos, abs_of_neg hden_neg]
      rw [hy1_abs, hx1_pos_form]
      set q := x' tn * (x' tn + y' tn) / (-den)
      have hq_nonneg : 0 ≤ q := by dsimp [q]; positivity
      calc
        |y' tn| * (x' tn + y' tn) / (-den)
          ≤ (1 / 10 * x' tn) * (x' tn + y' tn) / (-den) := by gcongr
        _ = 1 / 10 * q := by dsimp [q]; ring
        _ ≤ 3 / 10 * q := by linarith
        _ = 1 / 10 * (3 * x' tn * (x' tn + y' tn) / (-den)) := by dsimp [q]; ring
  have hseq_inv : ∀ n : ℕ,
      let cur := priorDiscreteSeq b c 0 1 (1 / 10) 0 n
      0 < cur.1 ∧ |cur.2.1| ≤ 1 / 10 * cur.1 := by
    intro n
    induction n with
    | zero =>
      simp [priorDiscreteSeq]
    | succ n ih =>
      rcases ih with ⟨hx_pos, hy_abs⟩
      rcases abs_le.mp hy_abs with ⟨hy_lo, hy_hi⟩
      set cur := priorDiscreteSeq b c 0 1 (1 / 10) 0 n
      have hxy_pos : 0 < cur.1 + cur.2.1 := by linarith
      have hden_neg : (1 + 1 : ℝ) * (cur.1 + cur.2.1) - 5 * cur.1 < 0 := by linarith
      set den := (1 + 1 : ℝ) * (cur.1 + cur.2.1) - 5 * cur.1
      have hneg_den_pos : 0 < -den := neg_pos.mpr hden_neg
      set yn1 := cur.2.1 * (cur.1 + cur.2.1) / den
      set xn1 := cur.1 - 5 * cur.1 * yn1 / (cur.1 + cur.2.1)
      change 0 < xn1 ∧ |yn1| ≤ 1 / 10 * xn1
      have hxn1_eq : xn1 = 3 * cur.1 * (cur.1 + cur.2.1) / (-den) := by
        dsimp [xn1, yn1]
        have h1 : 5 * cur.1 * (cur.2.1 * (cur.1 + cur.2.1) / den) / (cur.1 + cur.2.1) =
            5 * cur.1 * cur.2.1 / den := by
          field_simp [hxy_pos.ne', hden_neg.ne]
        rw [h1, eq_div_iff hneg_den_pos.ne', sub_mul,
          show 5 * cur.1 * cur.2.1 / den * (-den) = -(5 * cur.1 * cur.2.1) by
            rw [mul_neg, div_mul_cancel₀ _ hden_neg.ne]]
        dsimp [den]
        ring
      have hxn1_pos : 0 < xn1 := by rw [hxn1_eq]; positivity
      refine ⟨hxn1_pos, ?_⟩
      have hyn1_abs : |yn1| = |cur.2.1| * (cur.1 + cur.2.1) / (-den) := by
        dsimp [yn1]
        rw [abs_div, abs_mul, abs_of_pos hxy_pos, abs_of_neg hden_neg]
      rw [hyn1_abs, hxn1_eq]
      set q := cur.1 * (cur.1 + cur.2.1) / (-den)
      have hq_nonneg : 0 ≤ q := by dsimp [q]; positivity
      calc
        |cur.2.1| * (cur.1 + cur.2.1) / (-den)
          ≤ (1 / 10 * cur.1) * (cur.1 + cur.2.1) / (-den) := by gcongr
        _ = 1 / 10 * q := by dsimp [q]; ring
        _ ≤ 3 / 10 * q := by linarith
        _ = 1 / 10 * (3 * cur.1 * (cur.1 + cur.2.1) / (-den)) := by dsimp [q]; ring
  have hvalid : ∀ n : ℕ,
      let cur := priorDiscreteSeq b c 0 1 (1 / 10) 0 n
      cur.1 + cur.2.1 ≠ 0 ∧
        (1 + c (0 + (n : ℝ))) * (cur.1 + cur.2.1) - b (0 + (n : ℝ)) * cur.1 ≠ 0 := by
    intro n
    rcases hseq_inv n with ⟨hx_pos, hy_abs⟩
    rcases abs_le.mp hy_abs with ⟨hy_lo, hy_hi⟩
    dsimp only
    change _ ∧ (1 + (1 : ℝ)) * _ - (5 : ℝ) * _ ≠ 0
    constructor <;> linarith
  rcases isPriorDiscreteSIRSol_of_seq hvalid with ⟨hsol, hx0, hy0, hz0⟩
  refine ⟨⟨le_rfl, by norm_num, by norm_num, le_rfl, fun _ ↦ by norm_num⟩, ?_, ?_⟩
  · refine ⟨_, _, _, hsol, hx0, hy0, hz0, ?_, ?_⟩
    · intro τ hτ
      rw [mem_discreteTimeGrid_iff] at hτ
      rcases hτ with ⟨n, rfl⟩
      exact (hall_sols _ _ _ hsol hx0 hy0 n).1
    · rintro ⟨τ, hτ, _, hneg⟩
      rw [mem_discreteTimeGrid_iff] at hτ
      rcases hτ with ⟨n, rfl⟩
      linarith [(hall_sols _ _ _ hsol hx0 hy0 n).1]
  · intro x' y' z' hsol' hx0' hy0' _ τ hτ
    rw [mem_discreteTimeGrid_iff] at hτ
    rcases hτ with ⟨n, rfl⟩
    exact (hall_sols x' y' z' hsol' hx0' hy0' n).1

/-- Sharp repaired discrete negativity theorem under positive one-step denominator: if `0 < x₀`,
`0 < y₀`, `0 ≤ z₀`, `1 + c t₀ < b t₀`, and `0 < (1 + c t₀) * (x₀ + y₀) - b t₀ * x₀`, then every
solution of `IsPriorDiscreteSIRSol` with initial values `(x₀, y₀, z₀)` satisfies `x (t₀ + 1) < 0`
(while keeping strictly positive total population `0 < x (t₀ + 1) + y (t₀ + 1) + z (t₀ + 1)`). -/
theorem priorDiscrete_exists_neg_susceptible_of_pos_denom {b c : ℝ → ℝ} {t₀ x₀ y₀ z₀ : ℝ}
    {x y z : ℝ → ℝ}
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hz₀ : 0 ≤ z₀)
    (hbc : 1 + c t₀ < b t₀) (hden : 0 < (1 + c t₀) * (x₀ + y₀) - b t₀ * x₀)
    (hsol : IsPriorDiscreteSIRSol b c t₀ x y z)
    (hxt₀ : x t₀ = x₀) (hyt₀ : y t₀ = y₀) (hzt₀ : z t₀ = z₀) :
    x (t₀ + 1) < 0 ∧
      ∃ τ ∈ discreteTimeGrid t₀, t₀ < τ ∧ x τ < 0 ∧ 0 < x τ + y τ + z τ := by
  have ht₀ : t₀ ∈ discreteTimeGrid t₀ := self_mem_discreteTimeGrid t₀
  have hden' : 0 < (1 + c t₀) * (x t₀ + y t₀) - b t₀ * x t₀ := by rwa [hxt₀, hyt₀]
  have hx1 := priorDiscrete_susceptible_add_one_factored hsol ht₀ hden'.ne'
  rw [hxt₀, hyt₀] at hx1
  have hnum_neg : x₀ * (x₀ + y₀) * (1 + c t₀ - b t₀) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hx₀ (add_pos hx₀ hy₀)) (sub_neg.mpr hbc)
  have hx1_neg : x (t₀ + 1) < 0 := by
    rw [hx1]
    exact div_neg_of_neg_of_pos hnum_neg hden
  have ht1 : t₀ + 1 ∈ discreteTimeGrid t₀ := add_one_mem_discreteTimeGrid ht₀
  have hsum := priorDiscrete_sum_eq hsol ht1
  rw [hxt₀, hyt₀, hzt₀] at hsum
  exact ⟨hx1_neg, t₀ + 1, ht1, by linarith, hx1_neg, by linarith⟩

/-- Sharp repaired discrete negativity theorem under the unqualified hypothesis
`∀ t, 1 + c t < b t`: for `0 < x₀`, `0 < y₀`, `0 ≤ z₀`, and any solution of
`IsPriorDiscreteSIRSol` with initial values `(x₀, y₀, z₀)`, the product `x (t₀ + 1) * y (t₀ + 1)`
is strictly negative, so either `x (t₀ + 1) < 0` or `y (t₀ + 1) < 0` (while total population
remains strictly positive). -/
theorem priorDiscrete_neg_susceptible_or_infected_of_gt_one_add {b c : ℝ → ℝ} {t₀ x₀ y₀ z₀ : ℝ}
    {x y z : ℝ → ℝ}
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hz₀ : 0 ≤ z₀)
    (hbc : ∀ t, 1 + c t < b t)
    (hsol : IsPriorDiscreteSIRSol b c t₀ x y z)
    (hxt₀ : x t₀ = x₀) (hyt₀ : y t₀ = y₀) (hzt₀ : z t₀ = z₀) :
    x (t₀ + 1) * y (t₀ + 1) < 0 ∧
      ∃ τ ∈ discreteTimeGrid t₀,
        t₀ < τ ∧ x τ * y τ < 0 ∧ (x τ < 0 ∨ y τ < 0) ∧ 0 < x τ + y τ + z τ := by
  have ht₀ : t₀ ∈ discreteTimeGrid t₀ := self_mem_discreteTimeGrid t₀
  have hmul_den := priorDiscrete_infected_mul_denom hsol ht₀
  rw [hxt₀, hyt₀] at hmul_den
  set den := (1 + c t₀) * (x₀ + y₀) - b t₀ * x₀
  have hden_ne : den ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hmul_den
    linarith [mul_pos hy₀ (add_pos hx₀ hy₀)]
  have hden_t₀ : (1 + c t₀) * (x t₀ + y t₀) - b t₀ * x t₀ ≠ 0 := by
    rwa [hxt₀, hyt₀]
  have hx1 := priorDiscrete_susceptible_add_one_factored hsol ht₀ hden_t₀
  have hy1 := priorDiscrete_infected_add_one hsol ht₀ hden_t₀
  rw [hxt₀, hyt₀] at hx1 hy1
  have hprod :
      x (t₀ + 1) * y (t₀ + 1) =
        x₀ * y₀ * (x₀ + y₀) ^ 2 * (1 + c t₀ - b t₀) / den ^ 2 := by
    rw [hx1, hy1]
    dsimp [den]
    rw [div_mul_div_comm, sq (x₀ + y₀), sq ((1 + c t₀) * (x₀ + y₀) - b t₀ * x₀)]
    congr 1
    ring
  have hnum_neg : x₀ * y₀ * (x₀ + y₀) ^ 2 * (1 + c t₀ - b t₀) < 0 := by
    have hpos : 0 < x₀ * y₀ * (x₀ + y₀) ^ 2 := by positivity
    exact mul_neg_of_pos_of_neg hpos (sub_neg.mpr (hbc t₀))
  have hprod_neg : x (t₀ + 1) * y (t₀ + 1) < 0 := by
    rw [hprod]
    exact div_neg_of_neg_of_pos hnum_neg (sq_pos_of_ne_zero hden_ne)
  have hor : x (t₀ + 1) < 0 ∨ y (t₀ + 1) < 0 := by
    rcases mul_neg_iff.mp hprod_neg with ⟨_, hy_neg⟩ | ⟨hx_neg, _⟩
    · exact Or.inr hy_neg
    · exact Or.inl hx_neg
  have ht1 : t₀ + 1 ∈ discreteTimeGrid t₀ := add_one_mem_discreteTimeGrid ht₀
  have hsum := priorDiscrete_sum_eq hsol ht1
  rw [hxt₀, hyt₀, hzt₀] at hsum
  exact ⟨hprod_neg, t₀ + 1, ht1, by linarith, hprod_neg, hor, by linarith⟩

end Papers.arxiv_2409_09157.DiscreteSIR

end
