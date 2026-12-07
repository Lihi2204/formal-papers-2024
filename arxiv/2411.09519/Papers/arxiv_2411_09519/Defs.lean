module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nataliya A. Balabanova, Manh Hong Duong,
   "Adaptive dynamics for individual payoff game-theoretic models of vaccination",
   arXiv:2411.09519 (v3), https://arxiv.org/abs/2411.09519. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Dynamics.Flow.OfLipschitz

/-!
# Core Vaccination Game Payoffs, Adaptive Dynamics, and Equilibrium Theory

This module formalizes under standard Lean axioms the foundational objects and analytical
infrastructure for the individual-payoff game-theoretic vaccination model and its adaptive
dynamics studied by Balabanova and Duong (`arXiv:2411.09519v3`, Sections 2 and 3).

## Main declarations

* `Papers.arxiv_2411_09519.populationCoverage`, `Papers.arxiv_2411_09519.expectedPayoff`,
  `Papers.arxiv_2411_09519.mutantPayoff`: mixed vaccine coverage `p = ε P + (1 - ε) Q` and
  individual vaccination payoffs.
* `Papers.arxiv_2411_09519.InvasionSucceeds`, `Papers.arxiv_2411_09519.selectionGradient`,
  `Papers.arxiv_2411_09519.adaptiveVectorField`: invasion fitness, selection gradient, and the
  vaccination adaptive-dynamics vector field `f(P) = -r - ε π'(P) (1 - P) + π(P)`.
* `Papers.arxiv_2411_09519.IsVaccinationProbability`: standing assumptions on the unvaccinated
  infection probability `π : ℝ → ℝ` with herd-immunity threshold `pStar ∈ (0, 1]`.
* `Papers.arxiv_2411_09519.IsAdaptiveSolution`,
  `Papers.arxiv_2411_09519.exists_isAdaptiveSolution_Ici`: ODE trajectories, affine motion above
  `pStar`, and global forward existence, `[0, 1]`-invariance, and uniqueness on `[0, ∞)`.
* `Papers.arxiv_2411_09519.equilibria`, `Papers.arxiv_2411_09519.IsNonDegenerateEquilibrium`,
  `Papers.arxiv_2411_09519.IsDegenerateEquilibrium`,
  `Papers.arxiv_2411_09519.IsLinearlyStableEquilibrium`,
  `Papers.arxiv_2411_09519.IsLinearlyUnstableEquilibrium`,
  `Papers.arxiv_2411_09519.IsAsymptoticallyStableEquilibrium`: equilibrium classification and
  nonlinear asymptotic stability of linearly stable equilibria.
* `Papers.arxiv_2411_09519.IsSymmetricNashEquilibrium`,
  `Papers.arxiv_2411_09519.IsStrictLocalNashEquilibrium`: symmetric Nash equilibrium notions
  and the second-derivative link between linear stability and strict local Nash optimality.

## Source correspondence

* `main.tex`, Section 2 (lines 70–120): population composition,
  expected payoff, invasion fitness, selection gradient, and vaccination adaptive dynamics ODE.
* `main.tex`, Section 3 (lines 121–302): standing assumptions on
  `π(p)`, phase-line trajectories, affine behavior for `P ≥ pStar`, equilibrium equation, linear
  and nonlinear stability, and Nash equilibrium characterization.

## Formalization Notes

* In `arXiv:2411.09519v3`, Section 2.1, Eq. (2.1) writes `-r p - π(p)(1 - P)` with lowercase `p`
  in the first term, whereas substituting `p = ε P + (1 - ε) Q` in Eq. (2.3) gives
  `-r P - π(ε P + (1 - ε) Q)(1 - P)` matching Bauch and Earn (2004); `expectedPayoff` uses
  `-r * P - π p * (1 - P)` accordingly.
* In Section 2.2, Eq. (2.4) writes `∂ A(x, y) / ∂ y |_{y = x}` after introducing the mutant
  payoff as `A(y, x)` (`A(y, x) > A(x, x)`); `selectionGradient` differentiates `y ↦ A y x` at
  `y = x`, matching the explicit calculation in Eqs. (2.5)–(2.6).
* In Section 3, item 2 of the standing assumptions writes `0 < π(p) < 1` for `p ∈ [0, 1]`,
  while items 4 and 5 specify `π(0) = 1` and `π(p) = 0` for `p > pStar`; in
  `IsVaccinationProbability`, strict bounds `0 < π(p) < 1` are required on `Set.Ioo 0 pStar`.
-/

public section

open Filter Set
open scoped Topology NNReal ContDiff

namespace Papers.arxiv_2411_09519

/-! ### Section 2: Vaccination Game Payoffs and Adaptive Dynamics -/

/-- Overall population vaccine coverage `p = ε P + (1 - ε) Q` when a proportion `ε` vaccinates
with probability `P` and the remaining proportion `1 - ε` vaccinates with probability `Q`. -/
def populationCoverage (ε P Q : ℝ) : ℝ := ε * P + (1 - ε) * Q

/-- Definitional expansion of `populationCoverage`. -/
theorem populationCoverage_def (ε P Q : ℝ) :
    populationCoverage ε P Q = ε * P + (1 - ε) * Q := by rfl

/-- In a monomorphic population (`Q = P`), overall vaccine coverage equals `P`. -/
@[simp, grind =]
theorem populationCoverage_self (ε P : ℝ) : populationCoverage ε P P = P := by
  unfold populationCoverage; ring

/-- When `ε = 0`, overall vaccine coverage equals the resident coverage `Q`. -/
@[simp, grind =]
theorem populationCoverage_zero_left (P Q : ℝ) : populationCoverage 0 P Q = Q := by
  unfold populationCoverage; ring

/-- When `ε = 1`, overall vaccine coverage equals `P`. -/
@[simp, grind =]
theorem populationCoverage_one_left (P Q : ℝ) : populationCoverage 1 P Q = P := by
  unfold populationCoverage; ring

/-- Convex combination invariance: `populationCoverage ε P Q ∈ [0, 1]` for `ε, P, Q ∈ [0, 1]`. -/
theorem populationCoverage_mem_Icc {ε P Q : ℝ} (hε : ε ∈ Icc 0 1) (hP : P ∈ Icc 0 1)
    (hQ : Q ∈ Icc 0 1) : populationCoverage ε P Q ∈ Icc 0 1 := by
  unfold populationCoverage
  exact ⟨by nlinarith [hε.1, hε.2, hP.1, hQ.1], by nlinarith [hε.1, hε.2, hP.2, hQ.2]⟩

/-- Derivative of `P' ↦ populationCoverage ε P' Q` with respect to the focal strategy `P'`. -/
theorem hasDerivAt_populationCoverage_left (ε P Q : ℝ) :
    HasDerivAt (fun P' ↦ populationCoverage ε P' Q) ε P := by
  unfold populationCoverage
  simpa using ((hasDerivAt_id P).const_mul ε).add_const ((1 - ε) * Q)

/-- Value of `deriv` of `P' ↦ populationCoverage ε P' Q`. -/
theorem deriv_populationCoverage_left (ε P Q : ℝ) :
    deriv (fun P' ↦ populationCoverage ε P' Q) P = ε :=
  (hasDerivAt_populationCoverage_left ε P Q).deriv

/-- Expected individual payoff `E(P, p) = -r P - π(p) (1 - P)` for vaccination strategy `P` at
population vaccine coverage `p`, relative vaccination risk `r`, and infection probability `π`. -/
def expectedPayoff (π : ℝ → ℝ) (r P p : ℝ) : ℝ := -r * P - π p * (1 - P)

/-- Definitional expansion of `expectedPayoff`. -/
theorem expectedPayoff_def (π : ℝ → ℝ) (r P p : ℝ) :
    expectedPayoff π r P p = -r * P - π p * (1 - P) := by rfl

/-- Individual payoff `E(P, ε P + (1 - ε) Q)` of a strategist vaccinating with probability `P`
when a fraction `ε` of the population adopts `P` and `1 - ε` adopts `Q`. -/
def mutantPayoff (π : ℝ → ℝ) (r ε P Q : ℝ) : ℝ :=
  expectedPayoff π r P (populationCoverage ε P Q)

/-- Definitional expansion of `mutantPayoff` via `expectedPayoff` and `populationCoverage`. -/
theorem mutantPayoff_def (π : ℝ → ℝ) (r ε P Q : ℝ) :
    mutantPayoff π r ε P Q = expectedPayoff π r P (populationCoverage ε P Q) := by rfl

/-- Explicit algebraic formula for `mutantPayoff`. -/
theorem mutantPayoff_eq (π : ℝ → ℝ) (r ε P Q : ℝ) :
    mutantPayoff π r ε P Q = -r * P - π (ε * P + (1 - ε) * Q) * (1 - P) := by rfl

/-- Along the monomorphic diagonal `Q = P`, `mutantPayoff` reduces to `-r P - π(P)(1 - P)`. -/
@[simp, grind =]
theorem mutantPayoff_diag (π : ℝ → ℝ) (r ε P : ℝ) :
    mutantPayoff π r ε P P = -r * P - π P * (1 - P) := by simp [mutantPayoff, expectedPayoff]

/-- At zero mutant share (`ε = 0`), `mutantPayoff` evaluates `π` at the resident strategy `Q`. -/
@[simp, grind =]
theorem mutantPayoff_zero_left (π : ℝ → ℝ) (r P Q : ℝ) :
    mutantPayoff π r 0 P Q = -r * P - π Q * (1 - P) := by simp [mutantPayoff, expectedPayoff]

/-- Successful mutant invasion condition `A(x, x) < A(y, x)` for mutant `y` against resident `x`. -/
def InvasionSucceeds (A : ℝ → ℝ → ℝ) (y x : ℝ) : Prop := A x x < A y x

/-- Definitional equivalence for `InvasionSucceeds`. -/
@[simp, grind =]
theorem invasionSucceeds_iff (A : ℝ → ℝ → ℝ) (y x : ℝ) :
    InvasionSucceeds A y x ↔ A x x < A y x := Iff.rfl

/-- Adaptive-dynamics selection gradient `(∂_y A(y, x))|_{y = x}` for an invasion payoff `A`. -/
noncomputable def selectionGradient (A : ℝ → ℝ → ℝ) (x : ℝ) : ℝ := deriv (fun y ↦ A y x) x

/-- Definitional expansion of `selectionGradient`. -/
theorem selectionGradient_def (A : ℝ → ℝ → ℝ) (x : ℝ) :
    selectionGradient A x = deriv (fun y ↦ A y x) x := by rfl

/-- Adaptive-dynamics vector field `f(P) = -r - ε π'(P) (1 - P) + π(P)` for vaccination `P`. -/
noncomputable def adaptiveVectorField (π : ℝ → ℝ) (r ε P : ℝ) : ℝ :=
  -r - ε * deriv π P * (1 - P) + π P

/-- Definitional expansion of `adaptiveVectorField`. -/
theorem adaptiveVectorField_def (π : ℝ → ℝ) (r ε P : ℝ) :
    adaptiveVectorField π r ε P = -r - ε * deriv π P * (1 - P) + π P := by rfl

/-- When `ε = 0`, the adaptive vector field simplifies to `-r + π(P)`. -/
@[simp, grind =]
theorem adaptiveVectorField_zero_eps (π : ℝ → ℝ) (r P : ℝ) :
    adaptiveVectorField π r 0 P = -r + π P := by unfold adaptiveVectorField; ring

/-- Partial derivative of `mutantPayoff π r ε · Q` with respect to the focal strategy `P`. -/
theorem hasDerivAt_mutantPayoff_left {π : ℝ → ℝ} {r ε P Q d : ℝ}
    (hπ : HasDerivAt π d (populationCoverage ε P Q)) :
    HasDerivAt (fun P' ↦ mutantPayoff π r ε P' Q)
      (-r - ε * d * (1 - P) + π (populationCoverage ε P Q)) P := by
  have h1 : HasDerivAt (fun P' ↦ -r * P') (-r * 1) P := (hasDerivAt_id P).const_mul (-r)
  have h2 : HasDerivAt (fun P' ↦ π (populationCoverage ε P' Q)) (d * ε) P :=
    hπ.comp P (hasDerivAt_populationCoverage_left ε P Q)
  have h3 : HasDerivAt (fun P' ↦ 1 - P') (0 - 1) P :=
    (hasDerivAt_const P (1 : ℝ)).fun_sub (hasDerivAt_id P)
  convert h1.fun_sub (h2.fun_mul h3) using 1
  · ext P'; unfold mutantPayoff expectedPayoff; ring
  · ring

/-- Value of `deriv` of `P' ↦ mutantPayoff π r ε P' Q` when `π` is differentiable at the
mixed coverage `populationCoverage ε P Q`. -/
theorem deriv_mutantPayoff_left {π : ℝ → ℝ} {r ε P Q : ℝ}
    (hπ : DifferentiableAt ℝ π (populationCoverage ε P Q)) :
    deriv (fun P' ↦ mutantPayoff π r ε P' Q) P =
      -r - ε * deriv π (populationCoverage ε P Q) * (1 - P) + π (populationCoverage ε P Q) :=
  (hasDerivAt_mutantPayoff_left hπ.hasDerivAt).deriv

/-- Derivative of `P' ↦ mutantPayoff π r ε P' P` evaluated at the resident strategy `P`. -/
theorem hasDerivAt_mutantPayoff_diag {π : ℝ → ℝ} {r ε P : ℝ} (hπ : DifferentiableAt ℝ π P) :
    HasDerivAt (fun P' ↦ mutantPayoff π r ε P' P) (adaptiveVectorField π r ε P) P := by
  have hcov : populationCoverage ε P P = P := populationCoverage_self ε P
  have h := hasDerivAt_mutantPayoff_left (r := r) (ε := ε) (P := P) (Q := P)
    (hcov.symm ▸ hπ.hasDerivAt)
  simpa only [hcov, adaptiveVectorField] using h

/-- The selection gradient of `mutantPayoff π r ε` equals `adaptiveVectorField π r ε`. -/
theorem selectionGradient_mutantPayoff {π : ℝ → ℝ} {r ε P : ℝ} (hπ : DifferentiableAt ℝ π P) :
    selectionGradient (mutantPayoff π r ε) P = adaptiveVectorField π r ε P :=
  (hasDerivAt_mutantPayoff_diag hπ).deriv

private theorem iteratedDeriv_two_eq_deriv_deriv (π : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv 2 π x = deriv (deriv π) x := by rw [iteratedDeriv_eq_iterate]; rfl

/-- Second partial derivative of `P' ↦ mutantPayoff π r ε P' Q` for a `C^2` function `π`. -/
theorem deriv2_mutantPayoff_left {π : ℝ → ℝ} (hπ : ContDiff ℝ 2 π) (r ε P Q : ℝ) :
    deriv (deriv (fun P' ↦ mutantPayoff π r ε P' Q)) P =
      2 * ε * deriv π (populationCoverage ε P Q) -
        ε ^ 2 * (1 - P) * iteratedDeriv 2 π (populationCoverage ε P Q) := by
  have hπ₁ : Differentiable ℝ π := hπ.differentiable (by decide)
  have hπ₂ : Differentiable ℝ (deriv π) := hπ.differentiable_deriv_two
  have hfun : deriv (fun P' ↦ mutantPayoff π r ε P' Q) =
      fun P' ↦ -r - ε * deriv π (populationCoverage ε P' Q) * (1 - P') +
        π (populationCoverage ε P' Q) := funext fun _ ↦ deriv_mutantPayoff_left (hπ₁ _)
  rw [hfun, iteratedDeriv_two_eq_deriv_deriv]
  have hd1 : HasDerivAt (fun P' ↦ ε * deriv π (populationCoverage ε P' Q))
      (ε * (deriv (deriv π) (populationCoverage ε P Q) * ε)) P :=
    ((hπ₂ _).hasDerivAt.comp P (hasDerivAt_populationCoverage_left ε P Q)).const_mul ε
  have hd2 : HasDerivAt (fun P' ↦ 1 - P') (0 - 1) P :=
    (hasDerivAt_const P (1 : ℝ)).fun_sub (hasDerivAt_id P)
  have hd3 : HasDerivAt (fun P' ↦ π (populationCoverage ε P' Q))
      (deriv π (populationCoverage ε P Q) * ε) P :=
    (hπ₁ _).hasDerivAt.comp P (hasDerivAt_populationCoverage_left ε P Q)
  convert (((hasDerivAt_const P (-r)).fun_sub (hd1.fun_mul hd2)).fun_add hd3).deriv using 1; ring

/-- Derivative of `adaptiveVectorField π r ε` at `P` for a `C^2` infection probability `π`. -/
theorem hasDerivAt_adaptiveVectorField {π : ℝ → ℝ} (hπ : ContDiff ℝ 2 π) (r ε P : ℝ) :
    HasDerivAt (adaptiveVectorField π r ε)
      (deriv π P * (1 + ε) - ε * (1 - P) * iteratedDeriv 2 π P) P := by
  have hπ₁ : Differentiable ℝ π := hπ.differentiable (by decide)
  have hπ₂ : Differentiable ℝ (deriv π) := hπ.differentiable_deriv_two
  rw [iteratedDeriv_two_eq_deriv_deriv]
  have hd1 : HasDerivAt (fun P' ↦ ε * deriv π P') (ε * deriv (deriv π) P) P :=
    (hπ₂ P).hasDerivAt.const_mul ε
  have hd2 : HasDerivAt (fun P' ↦ 1 - P') (0 - 1) P :=
    (hasDerivAt_const P (1 : ℝ)).fun_sub (hasDerivAt_id P)
  convert ((hasDerivAt_const P (-r)).fun_sub (hd1.fun_mul hd2)).fun_add (hπ₁ P).hasDerivAt using 1
  · ext P'; unfold adaptiveVectorField; ring
  · ring

/-- Explicit formula for `deriv (adaptiveVectorField π r ε) P` when `π` is `C^2`. -/
theorem deriv_adaptiveVectorField {π : ℝ → ℝ} (hπ : ContDiff ℝ 2 π) (r ε P : ℝ) :
    deriv (adaptiveVectorField π r ε) P =
      deriv π P * (1 + ε) - ε * (1 - P) * iteratedDeriv 2 π P :=
  (hasDerivAt_adaptiveVectorField hπ r ε P).deriv

/-- Equilibrium equation rearrangement `f(P) = 0 ↔ π(P) - r = ε π'(P) (1 - P)`. -/
theorem adaptiveVectorField_eq_zero_iff (π : ℝ → ℝ) (r ε P : ℝ) :
    adaptiveVectorField π r ε P = 0 ↔ π P - r = ε * deriv π P * (1 - P) := by
  unfold adaptiveVectorField; constructor <;> intro h <;> linarith

/-! ### Section 3: Standing Assumptions on the Infection Probability Function -/

/-- Standing epidemiological assumptions on the unvaccinated infection probability `π : ℝ → ℝ`
with herd-immunity threshold `pStar ∈ (0, 1]`: `π` is smooth (`C^∞`) on `ℝ`, strictly between
`0` and `1` on `(0, pStar)`, nonincreasing on `[0, 1]`, equal to `1` at `0`, and identically
`0` above `pStar`. -/
structure IsVaccinationProbability (π : ℝ → ℝ) (pStar : ℝ) : Prop where
  /-- The herd-immunity threshold `pStar` is strictly positive. -/
  pStar_pos : 0 < pStar
  /-- The herd-immunity threshold `pStar` does not exceed full vaccination coverage `1`. -/
  pStar_le_one : pStar ≤ 1
  /-- The infection probability `π` is infinitely differentiable (`C^∞`) on `ℝ`. -/
  smooth : ContDiff ℝ (⊤ : ℕ∞) π
  /-- Below the herd-immunity threshold on `(0, pStar)`, `π(p)` lies strictly in `(0, 1)`. -/
  pos_lt_one_on_Ioo : ∀ p ∈ Ioo 0 pStar, 0 < π p ∧ π p < 1
  /-- The infection probability `π` is nonincreasing on `[0, 1]`. -/
  antitoneOn_Icc : AntitoneOn π (Icc 0 1)
  /-- At zero coverage (`p = 0`), an unvaccinated individual is infected with probability `1`. -/
  apply_zero : π 0 = 1
  /-- Strictly above `pStar`, the infection probability vanishes identically. -/
  eq_zero_of_gt : ∀ p, pStar < p → π p = 0

namespace IsVaccinationProbability

variable {π : ℝ → ℝ} {pStar : ℝ}

/-- An infection probability function satisfying `IsVaccinationProbability` is continuous. -/
theorem continuous (hπ : IsVaccinationProbability π pStar) : Continuous π := hπ.smooth.continuous

/-- An infection probability function satisfying `IsVaccinationProbability` is differentiable. -/
theorem differentiable (hπ : IsVaccinationProbability π pStar) : Differentiable ℝ π :=
  hπ.smooth.differentiable (by simp)

/-- An infection probability function satisfying `IsVaccinationProbability` is `C^2`. -/
theorem contDiff_two (hπ : IsVaccinationProbability π pStar) : ContDiff ℝ 2 π :=
  hπ.smooth.of_le (by simp)

/-- The derivative `deriv π` of a valid infection probability function is smooth (`C^∞`). -/
theorem contDiff_deriv (hπ : IsVaccinationProbability π pStar) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv π) := (contDiff_infty_iff_deriv.mp hπ.smooth).2

/-- Every iterated derivative `iteratedDeriv n π` is smooth (`C^∞`). -/
theorem contDiff_iteratedDeriv (hπ : IsVaccinationProbability π pStar) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv n π) := by
  rw [iteratedDeriv_eq_iterate]; exact hπ.smooth.iterate_deriv n

/-- The adaptive vector field `adaptiveVectorField π r ε` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_adaptiveVectorField (hπ : IsVaccinationProbability π pStar) (r ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (adaptiveVectorField π r ε) := by
  unfold adaptiveVectorField
  exact ((contDiff_const.sub ((contDiff_const.mul hπ.contDiff_deriv).mul
    (contDiff_const.sub contDiff_id))).add hπ.smooth)

/-- Continuity of `adaptiveVectorField π r ε` under `IsVaccinationProbability`. -/
theorem continuous_adaptiveVectorField (hπ : IsVaccinationProbability π pStar) (r ε : ℝ) :
    Continuous (adaptiveVectorField π r ε) := (hπ.contDiff_adaptiveVectorField r ε).continuous

/-- Differentiability of `adaptiveVectorField π r ε` under `IsVaccinationProbability`. -/
theorem differentiable_adaptiveVectorField (hπ : IsVaccinationProbability π pStar) (r ε : ℝ) :
    Differentiable ℝ (adaptiveVectorField π r ε) :=
  (hπ.contDiff_adaptiveVectorField r ε).differentiable (by simp)

/-- Derivative of `adaptiveVectorField π r ε` under `IsVaccinationProbability`. -/
theorem hasDerivAt_adaptiveVectorField (hπ : IsVaccinationProbability π pStar) (r ε P : ℝ) :
    HasDerivAt (adaptiveVectorField π r ε)
      (deriv π P * (1 + ε) - ε * (1 - P) * iteratedDeriv 2 π P) P :=
  Papers.arxiv_2411_09519.hasDerivAt_adaptiveVectorField hπ.contDiff_two r ε P

/-- Value of `deriv (adaptiveVectorField π r ε) P` under `IsVaccinationProbability`. -/
theorem deriv_adaptiveVectorField (hπ : IsVaccinationProbability π pStar) (r ε P : ℝ) :
    deriv (adaptiveVectorField π r ε) P =
      deriv π P * (1 + ε) - ε * (1 - P) * iteratedDeriv 2 π P :=
  Papers.arxiv_2411_09519.deriv_adaptiveVectorField hπ.contDiff_two r ε P

/-- Second partial derivative of `mutantPayoff` under `IsVaccinationProbability`. -/
theorem deriv2_mutantPayoff_left (hπ : IsVaccinationProbability π pStar) (r ε P Q : ℝ) :
    deriv (deriv (fun P' ↦ mutantPayoff π r ε P' Q)) P =
      2 * ε * deriv π (populationCoverage ε P Q) -
        ε ^ 2 * (1 - P) * iteratedDeriv 2 π (populationCoverage ε P Q) :=
  Papers.arxiv_2411_09519.deriv2_mutantPayoff_left hπ.contDiff_two r ε P Q

/-- By continuity of `π`, `π(p) = 0` for all `p ≥ pStar`. -/
theorem eq_zero_of_ge (hπ : IsVaccinationProbability π pStar) {p : ℝ} (hp : pStar ≤ p) :
    π p = 0 := by
  rcases hp.eq_or_lt with rfl | hlt
  · have hlim : Tendsto π (nhdsWithin pStar (Ioi pStar)) (nhds (π pStar)) :=
      hπ.continuous.continuousAt.continuousWithinAt
    have heq : π =ᶠ[nhdsWithin pStar (Ioi pStar)] fun _ ↦ (0 : ℝ) :=
      eventually_nhdsWithin_of_forall fun x hx ↦ hπ.eq_zero_of_gt x hx
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' heq.symm)
  · exact hπ.eq_zero_of_gt p hlt

/-- At the herd-immunity threshold `pStar`, `π(pStar) = 0`. -/
theorem apply_pStar (hπ : IsVaccinationProbability π pStar) : π pStar = 0 := hπ.eq_zero_of_ge le_rfl

/-- At full vaccination coverage `p = 1`, `π(1) = 0`. -/
theorem apply_one (hπ : IsVaccinationProbability π pStar) : π 1 = 0 :=
  hπ.eq_zero_of_ge hπ.pStar_le_one

/-- On `[0, pStar)`, the infection probability `π(p)` is strictly positive. -/
theorem pos_of_mem_Ico (hπ : IsVaccinationProbability π pStar) {p : ℝ} (hp : p ∈ Ico 0 pStar) :
    0 < π p := by
  rcases hp.1.eq_or_lt with rfl | hpos
  · rw [hπ.apply_zero]; exact zero_lt_one
  · exact (hπ.pos_lt_one_on_Ioo p ⟨hpos, hp.2⟩).1

/-- On `[0, 1]`, `π(p)` is nonnegative. -/
theorem nonneg_of_mem_Icc (hπ : IsVaccinationProbability π pStar) {p : ℝ} (hp : p ∈ Icc 0 1) :
    0 ≤ π p := by
  rcases lt_or_ge p pStar with hlt | hge
  · exact (hπ.pos_of_mem_Ico ⟨hp.1, hlt⟩).le
  · rw [hπ.eq_zero_of_ge hge]

/-- On `[0, 1]`, `π(p) ≤ 1`. -/
theorem le_one_of_mem_Icc (hπ : IsVaccinationProbability π pStar) {p : ℝ} (hp : p ∈ Icc 0 1) :
    π p ≤ 1 := hπ.apply_zero ▸ hπ.antitoneOn_Icc ⟨le_rfl, zero_le_one⟩ hp hp.1

/-- Strictly above `pStar`, `deriv π` vanishes identically. -/
theorem deriv_eq_zero_of_gt (hπ : IsVaccinationProbability π pStar) {p : ℝ} (hp : pStar < p) :
    deriv π p = 0 := by
  have heq : π =ᶠ[nhds p] fun _ ↦ (0 : ℝ) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hp) fun x hx ↦ hπ.eq_zero_of_gt x hx
  rw [heq.deriv_eq, deriv_const]

/-- By smoothness of `π`, `deriv π p = 0` for all `p ≥ pStar`. -/
theorem deriv_eq_zero_of_ge (hπ : IsVaccinationProbability π pStar) {p : ℝ} (hp : pStar ≤ p) :
    deriv π p = 0 := by
  rcases hp.eq_or_lt with rfl | hlt
  · have hlim : Tendsto (deriv π) (nhdsWithin pStar (Ioi pStar)) (nhds (deriv π pStar)) :=
      hπ.contDiff_deriv.continuous.continuousAt.continuousWithinAt
    have heq : deriv π =ᶠ[nhdsWithin pStar (Ioi pStar)] fun _ ↦ (0 : ℝ) :=
      eventually_nhdsWithin_of_forall fun _ hx ↦ hπ.deriv_eq_zero_of_gt hx
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' heq.symm)
  · exact hπ.deriv_eq_zero_of_gt hlt

private theorem iteratedDeriv_eq_zero_of_gt_aux (hπ : IsVaccinationProbability π pStar) :
    ∀ (n : ℕ) {p : ℝ}, pStar < p → iteratedDeriv n π p = 0
  | 0, p, hp => by simpa using hπ.eq_zero_of_gt p hp
  | n + 1, p, hp => by
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv n π =ᶠ[nhds p] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hp)
        fun _ hx ↦ hπ.iteratedDeriv_eq_zero_of_gt_aux n hx
    rw [heq.deriv_eq, deriv_const]

/-- Every positive-order iterated derivative `iteratedDeriv n π` (`1 ≤ n`) vanishes for all
`p ≥ pStar`. -/
theorem iteratedDeriv_eq_zero_of_ge (hπ : IsVaccinationProbability π pStar) {n : ℕ}
    (hn : 1 ≤ n) {p : ℝ} (hp : pStar ≤ p) : iteratedDeriv n π p = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rcases hp.eq_or_lt with rfl | hlt
  · have hlim : Tendsto (iteratedDeriv (1 + k) π) (nhdsWithin pStar (Ioi pStar))
        (nhds (iteratedDeriv (1 + k) π pStar)) :=
      (hπ.contDiff_iteratedDeriv (1 + k)).continuous.continuousAt.continuousWithinAt
    have heq : iteratedDeriv (1 + k) π =ᶠ[nhdsWithin pStar (Ioi pStar)] fun _ ↦ (0 : ℝ) :=
      eventually_nhdsWithin_of_forall fun _ hx ↦ hπ.iteratedDeriv_eq_zero_of_gt_aux (1 + k) hx
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' heq.symm)
  · exact hπ.iteratedDeriv_eq_zero_of_gt_aux (1 + k) hlt

/-- Since `π` is nonincreasing on `[0, 1]`, `deriv π p ≤ 0` for every `p ∈ [0, 1]`. -/
theorem deriv_nonpos_of_mem_Icc (hπ : IsVaccinationProbability π pStar) {p : ℝ}
    (hp : p ∈ Icc 0 1) : deriv π p ≤ 0 := by
  rw [← (hπ.differentiable p).hasDerivAt.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc zero_lt_one p hp)]
  exact hπ.antitoneOn_Icc.derivWithin_nonpos

/-- At `P = 0`, the adaptive vector field equals `1 - r - ε π'(0)`. -/
theorem adaptiveVectorField_zero (hπ : IsVaccinationProbability π pStar) (r ε : ℝ) :
    adaptiveVectorField π r ε 0 = 1 - r - ε * deriv π 0 := by
  unfold adaptiveVectorField; rw [hπ.apply_zero]; ring

/-- For `r < 1` and `0 ≤ ε`, the adaptive vector field is strictly positive at `P = 0`. -/
theorem adaptiveVectorField_zero_pos (hπ : IsVaccinationProbability π pStar) {r ε : ℝ}
    (hr : r < 1) (hε : 0 ≤ ε) : 0 < adaptiveVectorField π r ε 0 := by
  rw [hπ.adaptiveVectorField_zero]
  nlinarith [hπ.deriv_nonpos_of_mem_Icc (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)]

/-- For all `P ≥ pStar`, the adaptive vector field is constant and equal to `-r`. -/
theorem adaptiveVectorField_eq_neg_r_of_ge (hπ : IsVaccinationProbability π pStar) {r ε P : ℝ}
    (hP : pStar ≤ P) : adaptiveVectorField π r ε P = -r := by
  unfold adaptiveVectorField; rw [hπ.eq_zero_of_ge hP, hπ.deriv_eq_zero_of_ge hP]; ring

/-- At `P = 1`, the adaptive vector field equals `-r`. -/
theorem adaptiveVectorField_one (hπ : IsVaccinationProbability π pStar) (r ε : ℝ) :
    adaptiveVectorField π r ε 1 = -r := hπ.adaptiveVectorField_eq_neg_r_of_ge hπ.pStar_le_one

end IsVaccinationProbability

/-! ### ODE Trajectories, Affine Motion Above `pStar`, and Global Invariance -/

/-- A function `P : ℝ → ℝ` solves the adaptive dynamics ODE `P'(t) = f(P(t))` on a time set `s`. -/
def IsAdaptiveSolution (π : ℝ → ℝ) (r ε : ℝ) (P : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt P (adaptiveVectorField π r ε (P t)) t

/-- Definitional equivalence for `IsAdaptiveSolution`. -/
@[simp, grind =]
theorem isAdaptiveSolution_iff (π : ℝ → ℝ) (r ε : ℝ) (P : ℝ → ℝ) (s : Set ℝ) :
    IsAdaptiveSolution π r ε P s ↔
      ∀ t ∈ s, HasDerivAt P (adaptiveVectorField π r ε (P t)) t := Iff.rfl

/-- Restriction of an adaptive dynamics solution to a smaller time domain. -/
theorem IsAdaptiveSolution.mono {π : ℝ → ℝ} {r ε : ℝ} {P : ℝ → ℝ} {s₁ s₂ : Set ℝ}
    (hP : IsAdaptiveSolution π r ε P s₂) (hs : s₁ ⊆ s₂) : IsAdaptiveSolution π r ε P s₁ :=
  fun t ht ↦ hP t (hs ht)

/-- Every solution of `IsAdaptiveSolution` on `s` is continuous on `s`. -/
theorem IsAdaptiveSolution.continuousOn {π : ℝ → ℝ} {r ε : ℝ} {P : ℝ → ℝ} {s : Set ℝ}
    (hP : IsAdaptiveSolution π r ε P s) : ContinuousOn P s :=
  fun t ht ↦ (hP t ht).continuousAt.continuousWithinAt

/-- Any zero `P₀` of `adaptiveVectorField` defines a constant ODE solution on every time set. -/
theorem isAdaptiveSolution_const_of_eq_zero {π : ℝ → ℝ} {r ε P₀ : ℝ}
    (hP₀ : adaptiveVectorField π r ε P₀ = 0) (s : Set ℝ) :
    IsAdaptiveSolution π r ε (fun _ ↦ P₀) s :=
  fun t _ ↦ by simpa [hP₀] using hasDerivAt_const t P₀

/-- Whenever a trajectory stays above `pStar` on `s`, its derivative is identically `-r` on `s`. -/
theorem IsAdaptiveSolution.hasDerivAt_of_ge_pStar {π : ℝ → ℝ} {pStar r ε : ℝ} {P : ℝ → ℝ}
    {s : Set ℝ} (hπ : IsVaccinationProbability π pStar) (hP : IsAdaptiveSolution π r ε P s)
    (hge : ∀ t ∈ s, pStar ≤ P t) : ∀ t ∈ s, HasDerivAt P (-r) t :=
  fun t ht ↦ by simpa only [hπ.adaptiveVectorField_eq_neg_r_of_ge (hge t ht)] using hP t ht

/-- On any convex time set `s` where `P(t) ≥ pStar`, an adaptive-dynamics trajectory evolves
affinely with slope `-r`: `P t₂ - P t₁ = -r * (t₂ - t₁)`. -/
theorem IsAdaptiveSolution.sub_eq_neg_r_mul_of_ge_pStar {π : ℝ → ℝ} {pStar r ε : ℝ}
    {P : ℝ → ℝ} {s : Set ℝ} (hπ : IsVaccinationProbability π pStar) (hs : Convex ℝ s)
    (hP : IsAdaptiveSolution π r ε P s) (hge : ∀ t ∈ s, pStar ≤ P t) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) : P t₂ - P t₁ = -r * (t₂ - t₁) := by
  let g : ℝ → ℝ := fun t ↦ P t + r * t
  have hg : ∀ t ∈ s, HasDerivWithinAt g 0 s t := fun t ht ↦ by
    have h1 := hP.hasDerivAt_of_ge_pStar hπ hge t ht
    have h2 : HasDerivAt (fun τ ↦ r * τ) r t := by simpa using (hasDerivAt_id t).const_mul r
    have h3 : HasDerivAt g 0 t := by simpa [g] using h1.fun_add h2
    exact h3.hasDerivWithinAt
  have hnorm := hs.norm_image_sub_le_of_norm_hasDerivWithin_le hg
    (C := 0) (fun _ _ ↦ by simp) ht₁ ht₂
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero, g] at hnorm; linarith

/-- Specialization of affine motion above `pStar` to open time intervals `Ioo a b`. -/
theorem IsAdaptiveSolution.sub_eq_neg_r_mul_on_Ioo_of_ge_pStar {π : ℝ → ℝ} {pStar r ε a b : ℝ}
    {P : ℝ → ℝ} (hπ : IsVaccinationProbability π pStar)
    (hP : IsAdaptiveSolution π r ε P (Ioo a b)) (hge : ∀ t ∈ Ioo a b, pStar ≤ P t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Ioo a b) (ht₂ : t₂ ∈ Ioo a b) : P t₂ - P t₁ = -r * (t₂ - t₁) :=
  hP.sub_eq_neg_r_mul_of_ge_pStar hπ (convex_Ioo a b) hge ht₁ ht₂

private theorem exists_lipschitzOnWith_Icc {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (a b : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K f (Icc a b) := by
  rcases le_or_gt a b with hab | hba
  · obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab)
      hf.continuous_deriv_one.nnNorm.continuousOn
    exact ⟨‖deriv f x₀‖₊, (convex_Icc a b).lipschitzOnWith_of_nnNorm_deriv_le
      (fun x _ ↦ hf.differentiable (by decide) x) fun x hx ↦ hx₀ hx⟩
  · refine ⟨0, ?_⟩; rw [Icc_eq_empty (not_le_of_gt hba)]; exact fun _ hx ↦ False.elim hx

private theorem ge_of_hasDerivAt_pos_at_lower {v P : ℝ → ℝ} {a : ℝ}
    (hP : ∀ t ∈ Ici (0 : ℝ), HasDerivAt P (v (P t)) t) (ha0 : a ≤ P 0) (hva : 0 < v a) :
    ∀ t ≥ 0, a ≤ P t := by
  intro t₁ ht₁
  by_contra hlt; push Not at hlt
  let C : Set ℝ := Icc 0 t₁ ∩ P ⁻¹' Ici a
  have hC_closed : IsClosed C := ContinuousOn.preimage_isClosed_of_isClosed
    (fun t ht ↦ (hP t ht.1).continuousAt.continuousWithinAt) isClosed_Icc isClosed_Ici
  have hC_bdd : BddAbove C := ⟨t₁, fun s hs ↦ hs.1.2⟩
  set t₀ : ℝ := sSup C
  have ht₀ : t₀ ∈ C := hC_closed.csSup_mem ⟨0, ⟨le_rfl, ht₁⟩, ha0⟩ hC_bdd
  have ht₀_lt : t₀ < t₁ := lt_of_le_of_ne ht₀.1.2 fun heq ↦ by
    have hge : a ≤ P t₀ := ht₀.2; rw [heq] at hge; linarith
  have hlt_right : ∀ s ∈ Ioc t₀ t₁, P s < a := fun s hs ↦ by
    by_contra hsa; push Not at hsa
    exact hs.1.not_ge (le_csSup hC_bdd ⟨⟨ht₀.1.1.trans hs.1.le, hs.2⟩, hsa⟩)
  have hPt₀_le : P t₀ ≤ a := by
    have hcont : Tendsto P (nhdsWithin t₀ (Ioi t₀)) (nhds (P t₀)) :=
      (hP t₀ ht₀.1.1).continuousAt.continuousWithinAt
    refine le_of_tendsto hcont ?_
    filter_upwards [Ioo_mem_nhdsGT ht₀_lt] with s hs using (hlt_right s ⟨hs.1, hs.2.le⟩).le
  have hPt₀_eq : P t₀ = a := le_antisymm hPt₀_le ht₀.2
  have hd : HasDerivAt P (v a) t₀ := hPt₀_eq ▸ hP t₀ ht₀.1.1
  have hev_nonpos : ∀ᶠ h in nhdsWithin (0 : ℝ) (Ioi 0), h⁻¹ • (P (t₀ + h) - P t₀) ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht₀_lt)] with h hh
    have hPs : P (t₀ + h) - P t₀ < 0 := by
      rw [hPt₀_eq]; linarith [hlt_right (t₀ + h) ⟨by linarith [hh.1], by linarith [hh.2]⟩]
    simpa [smul_eq_mul] using (mul_neg_of_pos_of_neg (inv_pos.mpr hh.1) hPs).le
  linarith [le_of_tendsto hd.tendsto_slope_zero_right hev_nonpos]

private theorem le_of_hasDerivAt_neg_at_upper {v P : ℝ → ℝ} {b : ℝ}
    (hP : ∀ t ∈ Ici (0 : ℝ), HasDerivAt P (v (P t)) t) (hb0 : P 0 ≤ b) (hvb : v b < 0) :
    ∀ t ≥ 0, P t ≤ b := by
  have hneg : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun s ↦ -P s) ((fun x ↦ -v (-x)) (-P t)) t :=
    fun t ht ↦ by simpa using (hP t ht).fun_neg
  have h := ge_of_hasDerivAt_pos_at_lower (v := fun x ↦ -v (-x)) (P := fun s ↦ -P s) (a := -b)
    hneg (by linarith) (by simp; linarith)
  exact fun t ht ↦ by linarith [h t ht]

/-- Forward and backward uniqueness on `[0, ∞)` for trajectories of `adaptiveVectorField`:
any two solutions on `Ici 0` agreeing at some `t₀ ≥ 0` coincide everywhere on `Ici 0`. -/
theorem IsAdaptiveSolution.eqOn_Ici_of_eq {π : ℝ → ℝ} {pStar r ε : ℝ} {P₁ P₂ : ℝ → ℝ}
    (hπ : IsVaccinationProbability π pStar) (hP₁ : IsAdaptiveSolution π r ε P₁ (Ici 0))
    (hP₂ : IsAdaptiveSolution π r ε P₂ (Ici 0)) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (heq : P₁ t₀ = P₂ t₀) : EqOn P₁ P₂ (Ici 0) := by
  intro t ht
  set a : ℝ := min t₀ t; set b : ℝ := max t₀ t
  have hsub : Icc a b ⊆ Ici 0 := fun s hs ↦ (le_min ht₀ ht).trans hs.1
  have hc₁ : ContinuousOn P₁ (Icc a b) := hP₁.continuousOn.mono hsub
  have hc₂ : ContinuousOn P₂ (Icc a b) := hP₂.continuousOn.mono hsub
  obtain ⟨R, hR⟩ := ((isCompact_Icc.image_of_continuousOn hc₁).union
    (isCompact_Icc.image_of_continuousOn hc₂)).isBounded.subset_closedBall 0
  have hR_Icc : ∀ s ∈ Icc a b, P₁ s ∈ Icc (-R) R ∧ P₂ s ∈ Icc (-R) R := fun s hs ↦ by
    have h₁ := hR (Or.inl ⟨s, hs, rfl⟩); have h₂ := hR (Or.inr ⟨s, hs, rfl⟩)
    rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at h₁ h₂; exact ⟨h₁, h₂⟩
  obtain ⟨K, hLip⟩ := exists_lipschitzOnWith_Icc
    ((hπ.contDiff_adaptiveVectorField r ε).of_le (by simp)) (-R) R
  rcases le_total t₀ t with hle | hge
  · have ha : a = t₀ := min_eq_left hle; have hb : b = t := max_eq_right hle
    rw [ha, hb] at hc₁ hc₂ hR_Icc hsub
    exact ODE_solution_unique_of_mem_Icc_right (v := fun _ ↦ adaptiveVectorField π r ε)
      (s := fun _ ↦ Icc (-R) R) (fun _ _ ↦ hLip) hc₁
      (fun s hs ↦ (hP₁ s (hsub ⟨hs.1, hs.2.le⟩)).hasDerivWithinAt)
      (fun s hs ↦ (hR_Icc s ⟨hs.1, hs.2.le⟩).1) hc₂
      (fun s hs ↦ (hP₂ s (hsub ⟨hs.1, hs.2.le⟩)).hasDerivWithinAt)
      (fun s hs ↦ (hR_Icc s ⟨hs.1, hs.2.le⟩).2) heq ⟨hle, le_rfl⟩
  · have ha : a = t := min_eq_right hge; have hb : b = t₀ := max_eq_left hge
    rw [ha, hb] at hc₁ hc₂ hR_Icc hsub
    exact ODE_solution_unique_of_mem_Icc_left (v := fun _ ↦ adaptiveVectorField π r ε)
      (s := fun _ ↦ Icc (-R) R) (fun _ _ ↦ hLip) hc₁
      (fun s hs ↦ (hP₁ s (hsub ⟨hs.1.le, hs.2⟩)).hasDerivWithinAt)
      (fun s hs ↦ (hR_Icc s ⟨hs.1.le, hs.2⟩).1) hc₂
      (fun s hs ↦ (hP₂ s (hsub ⟨hs.1.le, hs.2⟩)).hasDerivWithinAt)
      (fun s hs ↦ (hR_Icc s ⟨hs.1.le, hs.2⟩).2) heq ⟨le_rfl, hge⟩

/-- Uniqueness of forward adaptive-dynamics solutions on `[0, ∞)` with the same initial state. -/
theorem IsAdaptiveSolution.eqOn_Ici {π : ℝ → ℝ} {pStar r ε : ℝ} {P₁ P₂ : ℝ → ℝ}
    (hπ : IsVaccinationProbability π pStar) (hP₁ : IsAdaptiveSolution π r ε P₁ (Ici 0))
    (hP₂ : IsAdaptiveSolution π r ε P₂ (Ici 0)) (h0 : P₁ 0 = P₂ 0) : EqOn P₁ P₂ (Ici 0) :=
  hP₁.eqOn_Ici_of_eq hπ hP₂ le_rfl h0

/-- Forward invariance of `[0, 1]` for any adaptive-dynamics trajectory when `r ∈ (0, 1)` and
`0 ≤ ε`. -/
theorem IsAdaptiveSolution.mem_Icc_of_mem_Icc {π : ℝ → ℝ} {pStar r ε : ℝ} {P : ℝ → ℝ}
    (hπ : IsVaccinationProbability π pStar) (hr : r ∈ Ioo 0 1) (hε : 0 ≤ ε)
    (hP : IsAdaptiveSolution π r ε P (Ici 0)) (hP₀ : P 0 ∈ Icc 0 1) :
    ∀ t ≥ 0, P t ∈ Icc 0 1 := fun t ht ↦
  ⟨ge_of_hasDerivAt_pos_at_lower hP hP₀.1 (hπ.adaptiveVectorField_zero_pos hr.2 hε) t ht,
   le_of_hasDerivAt_neg_at_upper hP hP₀.2
     (by rw [hπ.adaptiveVectorField_one]; linarith [hr.1]) t ht⟩

/-- Global forward existence, `[0, 1]`-invariance, and uniqueness of trajectories of the
adaptive-dynamics ODE starting at any `P₀ ∈ [0, 1]` when `r ∈ (0, 1)` and `ε ∈ [0, 1]`. -/
theorem exists_isAdaptiveSolution_Ici {π : ℝ → ℝ} {pStar r ε P₀ : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hr : r ∈ Ioo 0 1) (hε : ε ∈ Icc 0 1)
    (hP₀ : P₀ ∈ Icc 0 1) :
    ∃ P : ℝ → ℝ, IsAdaptiveSolution π r ε P (Ici 0) ∧ P 0 = P₀ ∧ (∀ t ≥ 0, P t ∈ Icc 0 1) ∧
      ∀ Q : ℝ → ℝ, IsAdaptiveSolution π r ε Q (Ici 0) → Q 0 = P₀ → EqOn Q P (Ici 0) := by
  obtain ⟨K, hLipF⟩ := exists_lipschitzOnWith_Icc
    ((hπ.contDiff_adaptiveVectorField r ε).of_le (by simp)) 0 1
  let clamp : ℝ → ℝ := fun x ↦ max 0 (min 1 x)
  have hclamp_lip : LipschitzWith 1 clamp := (LipschitzWith.id.const_min 1).const_max 0
  have hclamp_mem : ∀ x, clamp x ∈ Icc (0 : ℝ) 1 := fun x ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hclamp_eq : ∀ x ∈ Icc (0 : ℝ) 1, clamp x = x := fun x hx ↦ by
    simp [clamp, min_eq_right hx.2, max_eq_right hx.1]
  let v : ℝ → ℝ := fun x ↦ adaptiveVectorField π r ε (clamp x)
  have hv_lip : LipschitzWith K v := LipschitzWith.of_dist_le_mul fun x y ↦
    (hLipF.dist_le_mul (clamp x) (hclamp_mem x) (clamp y) (hclamp_mem y)).trans
      (mul_le_mul_of_nonneg_left (by simpa using hclamp_lip.dist_le_mul x y) K.coe_nonneg)
  let P : ℝ → ℝ := fun t ↦ TauCeti.flowOfLipschitz v hv_lip t P₀
  have hP_deriv_v : ∀ t : ℝ, HasDerivAt P (v (P t)) t :=
    fun t ↦ TauCeti.hasDerivAt_flowOfLipschitz hv_lip P₀ t
  have hP0 : P 0 = P₀ := by simp [P]
  have hv0 : 0 < v 0 := by
    simpa only [v, hclamp_eq 0 ⟨le_rfl, zero_le_one⟩] using
      hπ.adaptiveVectorField_zero_pos hr.2 hε.1
  have hv1 : v 1 < 0 := by
    simp only [v, hclamp_eq 1 ⟨zero_le_one, le_rfl⟩, hπ.adaptiveVectorField_one]; linarith [hr.1]
  have hP_Icc : ∀ t ≥ 0, P t ∈ Icc 0 1 := fun t ht ↦
    ⟨ge_of_hasDerivAt_pos_at_lower (fun s _ ↦ hP_deriv_v s) (hP0.symm ▸ hP₀.1) hv0 t ht,
     le_of_hasDerivAt_neg_at_upper (fun s _ ↦ hP_deriv_v s) (hP0.symm ▸ hP₀.2) hv1 t ht⟩
  have hP_sol : IsAdaptiveSolution π r ε P (Ici 0) := fun t ht ↦
    congrArg (adaptiveVectorField π r ε) (hclamp_eq (P t) (hP_Icc t ht)) ▸ hP_deriv_v t
  exact ⟨P, hP_sol, hP0, hP_Icc, fun Q hQ hQ0 ↦ hQ.eqOn_Ici hπ hP_sol (hQ0.trans hP0.symm)⟩

/-! ### Equilibria, Linear & Asymptotic Stability, and Nash Equilibria -/

/-- Set of equilibrium strategies in `[0, 1]` where `adaptiveVectorField π r ε` vanishes. -/
def equilibria (π : ℝ → ℝ) (r ε : ℝ) : Set ℝ :=
  {P ∈ Icc 0 1 | adaptiveVectorField π r ε P = 0}

/-- Definitional expansion of `equilibria`. -/
theorem equilibria_def (π : ℝ → ℝ) (r ε : ℝ) :
    equilibria π r ε = {P ∈ Icc 0 1 | adaptiveVectorField π r ε P = 0} := by rfl

/-- Membership characterization for `equilibria`. -/
@[simp, grind =]
theorem mem_equilibria_iff (π : ℝ → ℝ) (r ε P : ℝ) :
    P ∈ equilibria π r ε ↔ P ∈ Icc 0 1 ∧ adaptiveVectorField π r ε P = 0 := Iff.rfl

/-- Every equilibrium `P ∈ equilibria π r ε` satisfies `π(P) - r = ε π'(P) (1 - P)`. -/
theorem pi_sub_r_eq_of_mem_equilibria {π : ℝ → ℝ} {r ε P : ℝ} (hP : P ∈ equilibria π r ε) :
    π P - r = ε * deriv π P * (1 - P) :=
  (adaptiveVectorField_eq_zero_iff π r ε P).mp hP.2

/-- Every equilibrium `P ∈ equilibria π r ε` lies strictly inside `(0, pStar)` whenever
`r ∈ (0, 1)` and `0 ≤ ε`. -/
theorem mem_Ioo_pStar_of_mem_equilibria {π : ℝ → ℝ} {pStar r ε P : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hr : r ∈ Ioo 0 1) (hε : 0 ≤ ε)
    (hP : P ∈ equilibria π r ε) : P ∈ Ioo 0 pStar := by
  refine ⟨?_, ?_⟩
  · rcases hP.1.1.eq_or_lt with rfl | hpos
    · linarith [hπ.adaptiveVectorField_zero_pos hr.2 hε, hP.2]
    · exact hpos
  · by_contra hge; push Not at hge
    linarith [hπ.adaptiveVectorField_eq_neg_r_of_ge (r := r) (ε := ε) hge, hP.2, hr.1]

/-- Every equilibrium `P ∈ equilibria π r ε` lies strictly in `(0, 1)` when `r ∈ (0, 1)` and
`0 ≤ ε`. -/
theorem mem_Ioo_one_of_mem_equilibria {π : ℝ → ℝ} {pStar r ε P : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hr : r ∈ Ioo 0 1) (hε : 0 ≤ ε)
    (hP : P ∈ equilibria π r ε) : P ∈ Ioo 0 1 :=
  ⟨(mem_Ioo_pStar_of_mem_equilibria hπ hr hε hP).1,
   (mem_Ioo_pStar_of_mem_equilibria hπ hr hε hP).2.trans_le hπ.pStar_le_one⟩

/-- Nondegenerate equilibrium: `P ∈ equilibria π r ε` with nonzero Jacobian `f'(P) ≠ 0`. -/
def IsNonDegenerateEquilibrium (π : ℝ → ℝ) (r ε P : ℝ) : Prop :=
  P ∈ equilibria π r ε ∧ deriv (adaptiveVectorField π r ε) P ≠ 0

/-- Definitional equivalence for `IsNonDegenerateEquilibrium`. -/
@[simp, grind =]
theorem isNonDegenerateEquilibrium_iff (π : ℝ → ℝ) (r ε P : ℝ) :
    IsNonDegenerateEquilibrium π r ε P ↔
      P ∈ equilibria π r ε ∧ deriv (adaptiveVectorField π r ε) P ≠ 0 := Iff.rfl

/-- Degenerate (non-hyperbolic) equilibrium: `P ∈ equilibria π r ε` with `f'(P) = 0`. -/
def IsDegenerateEquilibrium (π : ℝ → ℝ) (r ε P : ℝ) : Prop :=
  P ∈ equilibria π r ε ∧ deriv (adaptiveVectorField π r ε) P = 0

/-- Definitional equivalence for `IsDegenerateEquilibrium`. -/
@[simp, grind =]
theorem isDegenerateEquilibrium_iff (π : ℝ → ℝ) (r ε P : ℝ) :
    IsDegenerateEquilibrium π r ε P ↔
      P ∈ equilibria π r ε ∧ deriv (adaptiveVectorField π r ε) P = 0 := Iff.rfl

/-- Linearly (hyperbolically) stable equilibrium: `P ∈ equilibria π r ε` with `f'(P) < 0`. -/
def IsLinearlyStableEquilibrium (π : ℝ → ℝ) (r ε P : ℝ) : Prop :=
  P ∈ equilibria π r ε ∧ deriv (adaptiveVectorField π r ε) P < 0

/-- Definitional equivalence for `IsLinearlyStableEquilibrium`. -/
@[simp, grind =]
theorem isLinearlyStableEquilibrium_iff (π : ℝ → ℝ) (r ε P : ℝ) :
    IsLinearlyStableEquilibrium π r ε P ↔
      P ∈ equilibria π r ε ∧ deriv (adaptiveVectorField π r ε) P < 0 := Iff.rfl

/-- Every linearly stable equilibrium is nondegenerate. -/
theorem IsLinearlyStableEquilibrium.isNonDegenerateEquilibrium {π : ℝ → ℝ} {r ε P : ℝ}
    (h : IsLinearlyStableEquilibrium π r ε P) : IsNonDegenerateEquilibrium π r ε P := ⟨h.1, h.2.ne⟩

/-- Linearly unstable equilibrium: `P ∈ equilibria π r ε` with `0 < f'(P)`. -/
def IsLinearlyUnstableEquilibrium (π : ℝ → ℝ) (r ε P : ℝ) : Prop :=
  P ∈ equilibria π r ε ∧ 0 < deriv (adaptiveVectorField π r ε) P

/-- Definitional equivalence for `IsLinearlyUnstableEquilibrium`. -/
@[simp, grind =]
theorem isLinearlyUnstableEquilibrium_iff (π : ℝ → ℝ) (r ε P : ℝ) :
    IsLinearlyUnstableEquilibrium π r ε P ↔
      P ∈ equilibria π r ε ∧ 0 < deriv (adaptiveVectorField π r ε) P := Iff.rfl

/-- Every linearly unstable equilibrium is nondegenerate. -/
theorem IsLinearlyUnstableEquilibrium.isNonDegenerateEquilibrium {π : ℝ → ℝ} {r ε P : ℝ}
    (h : IsLinearlyUnstableEquilibrium π r ε P) : IsNonDegenerateEquilibrium π r ε P :=
  ⟨h.1, h.2.ne'⟩

/-- Dichotomy for nondegenerate equilibria into linearly stable or linearly unstable points. -/
theorem isNonDegenerateEquilibrium_iff_stable_or_unstable (π : ℝ → ℝ) (r ε P : ℝ) :
    IsNonDegenerateEquilibrium π r ε P ↔
      IsLinearlyStableEquilibrium π r ε P ∨ IsLinearlyUnstableEquilibrium π r ε P := by
  simp only [IsNonDegenerateEquilibrium, IsLinearlyStableEquilibrium,
    IsLinearlyUnstableEquilibrium, ne_iff_lt_or_gt]; tauto

/-- Nonlinear Lyapunov and local asymptotic stability of an equilibrium `P₀` for forward
trajectories of the adaptive dynamics ODE on `[0, ∞)`. -/
def IsAsymptoticallyStableEquilibrium (π : ℝ → ℝ) (r ε P₀ : ℝ) : Prop :=
  P₀ ∈ equilibria π r ε ∧
    (∀ η > 0, ∃ δ > 0, ∀ P : ℝ → ℝ, IsAdaptiveSolution π r ε P (Ici 0) →
      |P 0 - P₀| < δ → ∀ t ≥ 0, |P t - P₀| < η) ∧
    (∃ δ > 0, ∀ P : ℝ → ℝ, IsAdaptiveSolution π r ε P (Ici 0) →
      |P 0 - P₀| < δ → Tendsto P atTop (nhds P₀))

/-- Definitional equivalence for `IsAsymptoticallyStableEquilibrium`. -/
@[simp, grind =]
theorem isAsymptoticallyStableEquilibrium_iff (π : ℝ → ℝ) (r ε P₀ : ℝ) :
    IsAsymptoticallyStableEquilibrium π r ε P₀ ↔
      P₀ ∈ equilibria π r ε ∧
        (∀ η > 0, ∃ δ > 0, ∀ P : ℝ → ℝ, IsAdaptiveSolution π r ε P (Ici 0) →
          |P 0 - P₀| < δ → ∀ t ≥ 0, |P t - P₀| < η) ∧
        (∃ δ > 0, ∀ P : ℝ → ℝ, IsAdaptiveSolution π r ε P (Ici 0) →
          |P 0 - P₀| < δ → Tendsto P atTop (nhds P₀)) := Iff.rfl

private theorem tendsto_of_hasDerivAt_pos_on_Ico {v P : ℝ → ℝ} {a P₀ : ℝ}
    (hv_cont : Continuous v) (hP : ∀ t ∈ Ici (0 : ℝ), HasDerivAt P (v (P t)) t)
    (ha0 : a ≤ P 0) (hlt_all : ∀ t ≥ 0, P t < P₀) (hpos : ∀ x ∈ Ico a P₀, 0 < v x) :
    (∀ t ≥ 0, a ≤ P t) ∧ (∀ t ≥ 0, |P t - P₀| ≤ |P 0 - P₀|) ∧ Tendsto P atTop (nhds P₀) := by
  have ha_le : ∀ t ≥ 0, a ≤ P t :=
    ge_of_hasDerivAt_pos_at_lower hP ha0 (hpos a ⟨le_rfl, ha0.trans_lt (hlt_all 0 le_rfl)⟩)
  have hP_cont : ContinuousOn P (Ici 0) := fun t ht ↦ (hP t ht).continuousAt.continuousWithinAt
  have hmono : MonotoneOn P (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hP_cont
      (fun t ht ↦ (hP t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    have ht0 : 0 ≤ t := interior_subset ht
    rw [(hP t ht0).deriv]; exact (hpos (P t) ⟨ha_le t ht0, hlt_all t ht0⟩).le
  let Q : ℝ → ℝ := fun t ↦ P (max 0 t)
  have hQ_mono : Monotone Q := fun s t hst ↦
    hmono (le_max_left 0 s) (le_max_left 0 t) (max_le_max_left 0 hst)
  have hQ_bdd : BddAbove (range Q) :=
    ⟨P₀, by rintro _ ⟨t, rfl⟩; exact (hlt_all (max 0 t) (le_max_left 0 t)).le⟩
  set L : ℝ := ⨆ t, Q t
  have hPQ_eq : P =ᶠ[atTop] Q := by
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht; simp [Q, max_eq_right ht]
  have hP_lim : Tendsto P atTop (nhds L) := (tendsto_atTop_ciSup hQ_mono hQ_bdd).congr' hPQ_eq.symm
  have hL_ge : a ≤ L := ha0.trans ((by simp [Q] : Q 0 = P 0) ▸ le_ciSup hQ_bdd (0 : ℝ))
  have hL_le : L ≤ P₀ := ciSup_le fun t ↦ (hlt_all (max 0 t) (le_max_left 0 t)).le
  have hL_eq : L = P₀ := by
    refine le_antisymm hL_le ?_
    by_contra hL_lt; push Not at hL_lt
    have hvL_pos : 0 < v L := hpos L ⟨hL_ge, hL_lt⟩
    have hv_lim : Tendsto (fun t ↦ v (P t)) atTop (nhds (v L)) :=
      hv_cont.continuousAt.tendsto.comp hP_lim
    obtain ⟨T₀, hT₀⟩ :=
      eventually_atTop.mp (hv_lim.eventually (Ici_mem_nhds (half_lt_self hvL_pos)))
    set T : ℝ := max 0 T₀
    have hT_nonneg : 0 ≤ T := le_max_left 0 T₀
    have hstep_pos : 0 < 2 * (P₀ - P T + 1) / v L :=
      div_pos (by linarith [hlt_all T hT_nonneg]) hvL_pos
    set T₁ : ℝ := T + 2 * (P₀ - P T + 1) / v L with hT₁_def
    have hTT₁ : T < T₁ := by linarith [hT₁_def, hstep_pos]
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope P (fun s ↦ v (P s)) hTT₁
      (hP_cont.mono fun s hs ↦ hT_nonneg.trans hs.1) (fun s hs ↦ hP s (hT_nonneg.trans hs.1.le))
    have hmul : (v L / 2) * (T₁ - T) ≤ v (P c) * (T₁ - T) := mul_le_mul_of_nonneg_right
      (hT₀ c ((le_max_right 0 T₀).trans hc.1.le)) (sub_nonneg.mpr hTT₁.le)
    have hslope' : v (P c) * (T₁ - T) = P T₁ - P T := by
      rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hTT₁.ne')]
    have hval : (v L / 2) * (T₁ - T) = P₀ - P T + 1 := by
      rw [hT₁_def, add_sub_cancel_left]; field_simp [hvL_pos.ne']
    linarith [hlt_all T₁ (hT_nonneg.trans hTT₁.le), hmul, hslope', hval]
  refine ⟨ha_le, fun t ht ↦ ?_, hL_eq ▸ hP_lim⟩
  have hPt_ge : P 0 ≤ P t := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
  rw [abs_of_neg (sub_neg.mpr (hlt_all t ht)), abs_of_neg (sub_neg.mpr (hlt_all 0 le_rfl))]
  linarith

/-- Reusable one-dimensional sign-attractivity theorem: if `f(P₀) = 0`, `f > 0` on `[a, P₀)`,
and `f < 0` on `(P₀, b]`, then any forward solution `P` on `[0, ∞)` with `P(0) ∈ [a, b]` stays
in `[a, b]`, moves monotonically toward `P₀` (`|P t - P₀| ≤ |P 0 - P₀|`), and converges to
`P₀` as `t → ∞`. -/
theorem tendsto_of_isAdaptiveSolution_sign {π : ℝ → ℝ} {pStar r ε a b P₀ : ℝ} {P : ℝ → ℝ}
    (hπ : IsVaccinationProbability π pStar) (hP₀_Icc : P₀ ∈ Icc a b)
    (hf₀ : adaptiveVectorField π r ε P₀ = 0)
    (hpos : ∀ x ∈ Ico a P₀, 0 < adaptiveVectorField π r ε x)
    (hneg : ∀ x ∈ Ioc P₀ b, adaptiveVectorField π r ε x < 0)
    (hP : IsAdaptiveSolution π r ε P (Ici 0)) (hP0 : P 0 ∈ Icc a b) :
    (∀ t ≥ 0, P t ∈ Icc a b) ∧ (∀ t ≥ 0, |P t - P₀| ≤ |P 0 - P₀|) ∧
      Tendsto P atTop (nhds P₀) := by
  have hconst : IsAdaptiveSolution π r ε (fun _ ↦ P₀) (Ici 0) :=
    isAdaptiveSolution_const_of_eq_zero hf₀ (Ici 0)
  rcases lt_trichotomy (P 0) P₀ with hlt0 | heq0 | hgt0
  · have hlt_all : ∀ t ≥ 0, P t < P₀ := fun t ht ↦ by
      by_contra hge; push Not at hge
      obtain ⟨s, hs, hPs⟩ := intermediate_value_Icc ht
        (hP.continuousOn.mono fun u hu ↦ hu.1) ⟨hlt0.le, hge⟩
      exact hlt0.ne (hP.eqOn_Ici_of_eq hπ hconst hs.1 hPs (le_rfl : (0 : ℝ) ∈ Ici 0))
    obtain ⟨ha_le, habs, hlim⟩ := tendsto_of_hasDerivAt_pos_on_Ico
      (hπ.continuous_adaptiveVectorField r ε) hP hP0.1 hlt_all hpos
    exact ⟨fun t ht ↦ ⟨ha_le t ht, (hlt_all t ht).le.trans hP₀_Icc.2⟩, habs, hlim⟩
  · have hall : EqOn P (fun _ ↦ P₀) (Ici 0) := hP.eqOn_Ici hπ hconst heq0
    refine ⟨fun t ht ↦ (hall ht).symm ▸ hP₀_Icc, fun t ht ↦ by simp [hall ht, heq0],
      tendsto_const_nhds.congr' ?_⟩
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht using (hall ht).symm
  · have hgt_all : ∀ t ≥ 0, P₀ < P t := fun t ht ↦ by
      by_contra hle; push Not at hle
      obtain ⟨s, hs, hPs⟩ := intermediate_value_Icc' ht
        (hP.continuousOn.mono fun u hu ↦ hu.1) ⟨hle, hgt0.le⟩
      exact hgt0.ne' (hP.eqOn_Ici_of_eq hπ hconst hs.1 hPs (le_rfl : (0 : ℝ) ∈ Ici 0))
    have hP_neg : ∀ t ∈ Ici (0 : ℝ),
        HasDerivAt (fun s ↦ -P s) ((fun x ↦ -adaptiveVectorField π r ε (-x)) (-P t)) t :=
      fun t ht ↦ by simpa using (hP t ht).fun_neg
    have hpos_neg : ∀ x ∈ Ico (-b) (-P₀), 0 < -adaptiveVectorField π r ε (-x) := fun x hx ↦ by
      linarith [hneg (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩]
    obtain ⟨hnb_le, habs_neg, hlim_neg⟩ := tendsto_of_hasDerivAt_pos_on_Ico
      ((hπ.continuous_adaptiveVectorField r ε).neg.comp continuous_neg) hP_neg
      (neg_le_neg hP0.2) (fun t ht ↦ neg_lt_neg (hgt_all t ht)) hpos_neg
    refine ⟨fun t ht ↦ ⟨hP₀_Icc.1.trans (hgt_all t ht).le, by linarith [hnb_le t ht]⟩,
      fun t ht ↦ ?_, by simpa using hlim_neg.neg⟩
    have h1 := habs_neg t ht
    have h2 : |-P t - -P₀| = |P t - P₀| := by rw [← abs_neg]; ring_nf
    have h3 : |-P 0 - -P₀| = |P 0 - P₀| := by rw [← abs_neg]; ring_nf
    linarith

private theorem eventually_sign_of_hasDerivAt_neg {h : ℝ → ℝ} {x₀ d : ℝ}
    (hd : HasDerivAt h d x₀) (hneg : d < 0) :
    ∃ δ > 0, ∀ x, |x - x₀| < δ → (x < x₀ → h x₀ < h x) ∧ (x₀ < x → h x < h x₀) := by
  have hev := hd.tendsto_slope_zero.eventually (Iio_mem_nhds hneg)
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ, hδ_pos, fun x hx ↦ ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩⟩
  · have hu_neg : x - x₀ < 0 := sub_neg.mpr hlt
    have hq := hδ (by rwa [Real.dist_eq, sub_zero]) (Set.mem_compl_singleton_iff.mpr hu_neg.ne)
    simp only [add_sub_cancel, smul_eq_mul] at hq; nlinarith [inv_lt_zero.mpr hu_neg]
  · have hu_pos : 0 < x - x₀ := sub_pos.mpr hgt
    have hq := hδ (by rwa [Real.dist_eq, sub_zero]) (Set.mem_compl_singleton_iff.mpr hu_pos.ne')
    simp only [add_sub_cancel, smul_eq_mul] at hq; nlinarith [inv_pos.mpr hu_pos]

/-- Every linearly stable equilibrium `P₀` of `adaptiveVectorField π r ε` is locally
Lyapunov and asymptotically stable for forward ODE trajectories on `[0, ∞)`. -/
theorem IsLinearlyStableEquilibrium.isAsymptoticallyStableEquilibrium {π : ℝ → ℝ}
    {pStar r ε P₀ : ℝ} (hπ : IsVaccinationProbability π pStar)
    (h : IsLinearlyStableEquilibrium π r ε P₀) :
    IsAsymptoticallyStableEquilibrium π r ε P₀ := by
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := eventually_sign_of_hasDerivAt_neg
    (hπ.differentiable_adaptiveVectorField r ε P₀).hasDerivAt h.2
  set δ₀ : ℝ := r₀ / 2 with hδ₀_def
  have hδ₀_pos : 0 < δ₀ := half_pos hr₀_pos
  have hpos : ∀ x ∈ Ico (P₀ - δ₀) P₀, 0 < adaptiveVectorField π r ε x := fun x hx ↦ by
    have hdist : |x - P₀| < r₀ := by
      rw [abs_of_neg (sub_neg.mpr hx.2)]; linarith [hx.1, hδ₀_def, hr₀_pos]
    linarith [(hr₀ x hdist).1 hx.2, h.1.2]
  have hneg : ∀ x ∈ Ioc P₀ (P₀ + δ₀), adaptiveVectorField π r ε x < 0 := fun x hx ↦ by
    have hdist : |x - P₀| < r₀ := by
      rw [abs_of_pos (sub_pos.mpr hx.1)]; linarith [hx.2, hδ₀_def, hr₀_pos]
    linarith [(hr₀ x hdist).2 hx.1, h.1.2]
  have hP₀_Icc : P₀ ∈ Icc (P₀ - δ₀) (P₀ + δ₀) := ⟨by linarith, by linarith⟩
  refine ⟨h.1, fun η hη ↦ ⟨min δ₀ η, lt_min hδ₀_pos hη, fun P hP hP0 t ht ↦ ?_⟩,
    ⟨δ₀, hδ₀_pos, fun P hP hP0 ↦ ?_⟩⟩
  · have hd : |P 0 - P₀| < δ₀ := hP0.trans_le (min_le_left _ _)
    rw [abs_lt] at hd
    exact ((tendsto_of_isAdaptiveSolution_sign hπ hP₀_Icc h.1.2 hpos hneg hP
      ⟨by linarith, by linarith⟩).2.1 t ht).trans_lt (hP0.trans_le (min_le_right _ _))
  · rw [abs_lt] at hP0
    exact (tendsto_of_isAdaptiveSolution_sign hπ hP₀_Icc h.1.2 hpos hneg hP
      ⟨by linarith, by linarith⟩).2.2

/-! ### Game-Theoretic Symmetric and Strict Local Nash Equilibria -/

/-- Global symmetric Nash equilibrium `P₀ ∈ [0, 1]`: no alternative vaccination probability
`P ∈ [0, 1]` yields strictly higher payoff against a resident population playing `P₀`. -/
def IsSymmetricNashEquilibrium (π : ℝ → ℝ) (r ε P₀ : ℝ) : Prop :=
  P₀ ∈ Icc 0 1 ∧ ∀ P ∈ Icc 0 1, mutantPayoff π r ε P P₀ ≤ mutantPayoff π r ε P₀ P₀

/-- Definitional equivalence for `IsSymmetricNashEquilibrium`. -/
@[simp, grind =]
theorem isSymmetricNashEquilibrium_iff (π : ℝ → ℝ) (r ε P₀ : ℝ) :
    IsSymmetricNashEquilibrium π r ε P₀ ↔
      P₀ ∈ Icc 0 1 ∧ ∀ P ∈ Icc 0 1, mutantPayoff π r ε P P₀ ≤ mutantPayoff π r ε P₀ P₀ := Iff.rfl

/-- Strict local symmetric Nash equilibrium `P₀ ∈ [0, 1]`: all nearby distinct strategies
`P ∈ [0, 1] \ {P₀}` achieve strictly smaller payoff than `P₀` against `P₀`. -/
def IsStrictLocalNashEquilibrium (π : ℝ → ℝ) (r ε P₀ : ℝ) : Prop :=
  P₀ ∈ Icc 0 1 ∧
    ∀ᶠ P in nhdsWithin P₀ (Icc 0 1 \ {P₀}), mutantPayoff π r ε P P₀ < mutantPayoff π r ε P₀ P₀

/-- Definitional equivalence for `IsStrictLocalNashEquilibrium`. -/
@[simp, grind =]
theorem isStrictLocalNashEquilibrium_iff (π : ℝ → ℝ) (r ε P₀ : ℝ) :
    IsStrictLocalNashEquilibrium π r ε P₀ ↔
      P₀ ∈ Icc 0 1 ∧ ∀ᶠ P in nhdsWithin P₀ (Icc 0 1 \ {P₀}),
        mutantPayoff π r ε P P₀ < mutantPayoff π r ε P₀ P₀ := Iff.rfl

/-- Every symmetric Nash equilibrium is an adaptive-dynamics equilibrium when `r ∈ (0, 1)` and
`0 ≤ ε`. -/
theorem IsSymmetricNashEquilibrium.mem_equilibria {π : ℝ → ℝ} {pStar r ε P₀ : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hr : r ∈ Ioo 0 1) (hε : 0 ≤ ε)
    (h : IsSymmetricNashEquilibrium π r ε P₀) : P₀ ∈ equilibria π r ε := by
  refine ⟨h.1, ?_⟩
  have hg_deriv : HasDerivAt (fun P ↦ mutantPayoff π r ε P P₀)
      (adaptiveVectorField π r ε P₀) P₀ := hasDerivAt_mutantPayoff_diag (hπ.differentiable P₀)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hP₀_pos : 0 < P₀ := h.1.1.eq_or_lt.resolve_left
      fun h0 ↦ by subst h0; linarith [hπ.adaptiveVectorField_zero_pos hr.2 hε]
    obtain ⟨δ, hδ_pos, hδ⟩ := eventually_sign_of_hasDerivAt_neg hg_deriv hneg
    set d : ℝ := min (P₀ / 2) (δ / 2)
    have hd_pos : 0 < d := lt_min (half_pos hP₀_pos) (half_pos hδ_pos)
    have hmem : P₀ - d ∈ Icc 0 1 :=
      ⟨by linarith [min_le_left (P₀ / 2) (δ / 2)], by linarith [h.1.2]⟩
    have hdist : |(P₀ - d) - P₀| < δ := by
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos hd_pos]; linarith [min_le_right (P₀ / 2) (δ / 2)]
    linarith [(hδ (P₀ - d) hdist).1 (by linarith), h.2 (P₀ - d) hmem]
  · have hP₀_lt : P₀ < 1 := h.1.2.eq_or_lt.resolve_left
      fun h1 ↦ by subst h1; rw [hπ.adaptiveVectorField_one] at hpos; linarith [hr.1]
    obtain ⟨δ, hδ_pos, hδ⟩ := eventually_sign_of_hasDerivAt_neg hg_deriv.fun_neg
      (neg_lt_zero.mpr hpos)
    set d : ℝ := min ((1 - P₀) / 2) (δ / 2)
    have hd_pos : 0 < d := lt_min (half_pos (sub_pos.mpr hP₀_lt)) (half_pos hδ_pos)
    have hmem : P₀ + d ∈ Icc 0 1 :=
      ⟨by linarith [h.1.1], by linarith [min_le_left ((1 - P₀) / 2) (δ / 2)]⟩
    have hdist : |(P₀ + d) - P₀| < δ := by
      rw [add_sub_cancel_left, abs_of_pos hd_pos]; linarith [min_le_right ((1 - P₀) / 2) (δ / 2)]
    linarith [(hδ (P₀ + d) hdist).2 (by linarith), h.2 (P₀ + d) hmem]

/-- At `ε = 0`, every adaptive-dynamics equilibrium `P₀ ∈ equilibria π r 0` is a global
symmetric Nash equilibrium. -/
theorem isSymmetricNashEquilibrium_of_zero_eps {π : ℝ → ℝ} {r P₀ : ℝ}
    (hP₀ : P₀ ∈ equilibria π r 0) : IsSymmetricNashEquilibrium π r 0 P₀ := by
  refine ⟨hP₀.1, fun P _ ↦ ?_⟩
  have h0 : -r + π P₀ = 0 := by simpa using hP₀.2
  have hπ0 : π P₀ = r := by linarith
  simp only [mutantPayoff_zero_left, hπ0]; linarith

/-- Fundamental second-derivative identity relating `∂_P^2 E(P, ε P + (1 - ε) P₀)|_{P = P₀}`
to the Jacobian `f'(P₀)` of the adaptive-dynamics vector field:
`∂_P^2 E|_{P = P₀} = ε f'(P₀) + ε (1 - ε) π'(P₀)`. -/
theorem deriv2_mutantPayoff_at_equilibrium {π : ℝ → ℝ} {pStar : ℝ}
    (hπ : IsVaccinationProbability π pStar) (r ε P₀ : ℝ) :
    deriv (deriv (fun P ↦ mutantPayoff π r ε P P₀)) P₀ =
      ε * deriv (adaptiveVectorField π r ε) P₀ + ε * (1 - ε) * deriv π P₀ := by
  rw [hπ.deriv2_mutantPayoff_left r ε P₀ P₀, populationCoverage_self,
    hπ.deriv_adaptiveVectorField r ε P₀]; ring

/-- Every linearly stable equilibrium `P₀` is a strict local symmetric Nash equilibrium whenever
`ε ∈ (0, 1]`. -/
theorem IsLinearlyStableEquilibrium.isStrictLocalNashEquilibrium {π : ℝ → ℝ} {pStar r ε P₀ : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hε : ε ∈ Ioc 0 1)
    (h : IsLinearlyStableEquilibrium π r ε P₀) :
    IsStrictLocalNashEquilibrium π r ε P₀ := by
  refine ⟨h.1.1, ?_⟩
  let g : ℝ → ℝ := fun P ↦ mutantPayoff π r ε P P₀
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g := by
    unfold g mutantPayoff expectedPayoff populationCoverage
    exact ((contDiff_const.mul contDiff_id).sub
      ((hπ.smooth.comp ((contDiff_const.mul contDiff_id).add contDiff_const)).mul
        (contDiff_const.sub contDiff_id)))
  have hg_diff : Differentiable ℝ g := hg_smooth.differentiable (by simp)
  have hg'_diff : Differentiable ℝ (deriv g) :=
    (hg_smooth.of_le (by simp : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞))).differentiable_deriv_two
  have hg'_zero : deriv g P₀ = 0 := by
    rw [(hasDerivAt_mutantPayoff_diag (hπ.differentiable P₀)).deriv, h.1.2]
  have hg''_neg : deriv (deriv g) P₀ < 0 := by
    change deriv (deriv (fun P ↦ mutantPayoff π r ε P P₀)) P₀ < 0
    rw [deriv2_mutantPayoff_at_equilibrium hπ r ε P₀]
    have hterm1 : ε * deriv (adaptiveVectorField π r ε) P₀ < 0 := mul_neg_of_pos_of_neg hε.1 h.2
    have hterm2 : ε * (1 - ε) * deriv π P₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hε.1.le (sub_nonneg.mpr hε.2)) (hπ.deriv_nonpos_of_mem_Icc h.1.1)
    linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := eventually_sign_of_hasDerivAt_neg (hg'_diff P₀).hasDerivAt hg''_neg
  have hball : ∀ᶠ P in nhdsWithin P₀ {P₀}ᶜ, g P < g P₀ := by
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ, hδ_pos, fun P hP_dist hP_ne ↦ ?_⟩
    rcases lt_or_gt_of_ne (Set.mem_compl_singleton_iff.mp hP_ne) with hlt | hgt
    · obtain ⟨c, hc, hmvc⟩ := exists_hasDerivAt_eq_slope g (deriv g) hlt
        hg_diff.continuous.continuousOn fun x _ ↦ (hg_diff x).hasDerivAt
      have hc_dist : |c - P₀| < δ := by
        rw [abs_of_neg (sub_neg.mpr hc.2)]
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt)] at hP_dist
        linarith [hc.1]
      have hmul : 0 < deriv g c * (P₀ - P) :=
        mul_pos (by linarith [(hδ c hc_dist).1 hc.2, hg'_zero]) (sub_pos.mpr hlt)
      rw [hmvc, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')] at hmul; linarith
    · obtain ⟨c, hc, hmvc⟩ := exists_hasDerivAt_eq_slope g (deriv g) hgt
        hg_diff.continuous.continuousOn fun x _ ↦ (hg_diff x).hasDerivAt
      have hc_dist : |c - P₀| < δ := by
        rw [abs_of_pos (sub_pos.mpr hc.1)]
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)] at hP_dist
        linarith [hc.2]
      have hmul : deriv g c * (P - P₀) < 0 :=
        mul_neg_of_neg_of_pos (by linarith [(hδ c hc_dist).2 hc.1, hg'_zero]) (sub_pos.mpr hgt)
      rw [hmvc, div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne')] at hmul; linarith
  exact hball.filter_mono (nhdsWithin_mono P₀ (s := Icc 0 1 \ {P₀}) (t := {P₀}ᶜ) fun x hx ↦ hx.2)

end Papers.arxiv_2411_09519
