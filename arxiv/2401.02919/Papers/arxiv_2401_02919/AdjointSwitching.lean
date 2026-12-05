module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogna Jaszczak, Łukasz Płociniczak,
   "Optimal strategy for trail running with nutrition and fatigue factors", arXiv:2401.02919v1,
   https://arxiv.org/abs/2401.02919v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.MaximumPrinciple.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Adjoint System, Switching Function, Singular Controls, and Generalized Legendre–Clebsch Condition

This module formalizes the Pontryagin optimal control calculus in Section 3 of Bogna Jaszczak and
Łukasz Płociniczak, *Optimal strategy for trail running with nutrition and fatigue factors*
(`arXiv:2401.02919`), inside `namespace Papers.arxiv_2401_02919`:

1. **Printed vs. true augmented Pontryagin Hamiltonian**: compares the printed state-constrained
   Hamiltonian (`Dynamics.printedTrailHamiltonian`, which omits the gravitational slope term
   `-β * lv * sin α`) with the true dynamics-consistent Hamiltonian (`Dynamics.trailHamiltonian`),
   proves their coincidence on flat terrain (`α = 0`), exhibits a refutation witness for the
   printed spatial derivative on sloped routes, and derives all four partial derivatives matching
   the costate system.
2. **Complementarity, adjoint system, and flat-route shadow price**: formalizes nonnegativity and
   complementary slackness of the state-constraint penalty multiplier
   (`Dynamics.IsTrailComplementarityOn`), the four-component costate differential system
   (`Dynamics.IsTrailAdjointOn`) with free-state / unit-distance terminal conditions
   (`Dynamics.IsTrailAdjointTerminal`), and proves `lx ≡ 1` on `[0, 1]` whenever `α'(x(t)) = 0`.
3. **Backward costate integral representations, counterexamples, and repaired positivity**:
   establishes exact backward integral formulas for `lE` and `lQ` off finite breakpoint sets,
   constructs compiling interior (`E ∈ (0, 1)`) and upper-boundary (`E ≡ 1`) counterexamples to the
   unconditional sign claim `lE > 0 ∧ lQ < 0` on `[0, 1)`, and proves sharp positivity and
   negativity criteria under active lower-boundary regimes without upper-boundary dominance.
4. **Switching function, bang-bang maximization, singular controls, and GLC**: defines the control
   switching function (`Dynamics.trailSwitching`), the 5-branch candidate control law
   (`Dynamics.trailCandidateControl`), the first and second total derivatives of the switching
   function along the primal-dual dynamics (`Dynamics.trailSwitchingDeriv`,
   `Dynamics.trailSwitchingSecondDeriv`), the energy-boundary control and penalty multiplier
   (`Dynamics.trailBoundaryControl`, `Dynamics.trailBoundaryPenalty`), the interior singular
   control (`Dynamics.trailInteriorControl`) with exact cancellation of terrain curvature `α'(x)`
   when `ψ = 0`, and the Generalized Legendre–Clebsch coefficient (`Dynamics.trailGLC`) together
   with its upper-boundary reduction (`Dynamics.trailGLCUpperReduced`), calibration damping
   numerator identity, and uphill slope threshold.

## Main declarations

- `Dynamics.printedTrailHamiltonian`, `Dynamics.trailHamiltonian`,
  `Dynamics.trailHamiltonian_zero_slope`, `Dynamics.printedTrailHamiltonian_neg_deriv_x_ne_adjoint`,
  `Dynamics.hasDerivAt_trailHamiltonian_x`, `Dynamics.hasDerivAt_trailHamiltonian_v`,
  `Dynamics.hasDerivAt_trailHamiltonian_E`, `Dynamics.hasDerivAt_trailHamiltonian_Q`.
- `Dynamics.IsTrailComplementarityOn`, `Dynamics.IsTrailAdjointOn`,
  `Dynamics.IsTrailAdjointTerminal`, `Dynamics.trailAdjoint_lambdaX_eq_one_of_alpha_deriv_zero`.
- `Dynamics.trailAdjoint_lambdaE_eq_integral`, `Dynamics.trailAdjoint_lambdaQ_eq_neg_mul_integral`,
  `Dynamics.counterexample_lemma1_interior_zero`,
  `Dynamics.counterexample_lemma1_upper_boundary_neg`,
  `Dynamics.trailAdjoint_lambdaE_pos_iff`,
  `Dynamics.trailAdjoint_lambdaE_pos_of_lt_one`,
  `Dynamics.trailAdjoint_lambdaE_pos_of_terminal_zero_subarc`,
  `Dynamics.trailAdjoint_lambdaQ_neg_of_lambdaE_pos`.
- `Dynamics.trailSwitching`, `Dynamics.trailCandidateControl`, `Dynamics.trailSwitchingDeriv`,
  `Dynamics.trailBoundaryControl`, `Dynamics.trailBoundaryPenalty`,
  `Dynamics.trailSwitchingSecondDeriv`, `Dynamics.trailGLC`, `Dynamics.trailInteriorControl`,
  `Dynamics.trailGLCUpperReduced`, `Dynamics.trailUpperDampingNumerator_eq`,
  `Dynamics.trailGLC_eq_trailGLCUpperReduced`, `Dynamics.trailGLCUpperReduced_nonneg_iff`.

## Source correspondence

- `\label{eqn:Hamiltonian}`: `Dynamics.printedTrailHamiltonian`, `Dynamics.trailHamiltonian`,
  `Dynamics.trailHamiltonian_zero_slope`, `Dynamics.hasDerivAt_printedTrailHamiltonian_x`,
  `Dynamics.printedTrailHamiltonian_neg_deriv_x_ne_adjoint`.
- `\label{eqn:lambdaX}`, `\label{eqn:lambdaV}`, `\label{eqn:lambdaE}`, `\label{eqn:lambdaQ}`:
  `Dynamics.hasDerivAt_trailHamiltonian_x`, `Dynamics.hasDerivAt_trailHamiltonian_v`,
  `Dynamics.hasDerivAt_trailHamiltonian_E`, `Dynamics.hasDerivAt_trailHamiltonian_Q`,
  `Dynamics.IsTrailComplementarityOn`, `Dynamics.IsTrailAdjointOn`,
  `Dynamics.IsTrailAdjointTerminal`, `Dynamics.trailAdjoint_lambdaX_eq_one_of_alpha_deriv_zero`.
- `\label{lem:lambdas}`: `Dynamics.trailAdjoint_lambdaE_eq_integral`,
  `Dynamics.trailAdjoint_lambdaQ_eq_neg_mul_integral`,
  `Dynamics.counterexample_lemma1_interior_zero`,
  `Dynamics.counterexample_lemma1_upper_boundary_neg`,
  `Dynamics.trailAdjoint_lambdaE_pos_iff`,
  `Dynamics.trailAdjoint_lambdaE_pos_of_lt_one`,
  `Dynamics.trailAdjoint_lambdaE_pos_of_terminal_zero_subarc`,
  `Dynamics.trailAdjoint_lambdaQ_neg_of_lambdaE_pos`.
- `\label{eqn:switchingFunction}`, `\label{eqn:OptimalSolution}`:
  `Dynamics.trailSwitching`, `Dynamics.hasDerivAt_trailHamiltonian_f`,
  `Dynamics.trailHamiltonian_sub_eq_trailSwitching_mul`,
  `Dynamics.isMaxOn_trailHamiltonian_one_of_trailSwitching_pos`,
  `Dynamics.isMaxOn_trailHamiltonian_zero_of_trailSwitching_neg`,
  `Dynamics.trailCandidateControl`, `Dynamics.isMaxOn_trailHamiltonian_trailCandidateControl`.
- `\label{eqn:fInterior}`, `\label{eqn:fBoundary}`, `\label{eqn:etaValue}`, `\label{eqn:GLC}`:
  `Dynamics.trailSwitchingDeriv`, `Dynamics.hasDerivAt_trailSwitching`,
  `Dynamics.trailBoundaryControl`, `Dynamics.energyDeriv_eq_zero_iff_eq_trailBoundaryControl`,
  `Dynamics.trailBoundaryPenalty`,
  `Dynamics.trailSwitchingDeriv_eq_zero_iff_eq_trailBoundaryPenalty`,
  `Dynamics.trailSwitchingSecondDeriv`, `Dynamics.hasDerivAt_trailSwitchingDeriv`,
  `Dynamics.trailGLC`, `Dynamics.hasDerivAt_trailSwitchingSecondDeriv_f`,
  `Dynamics.trailInteriorControl`, `Dynamics.trailSwitchingSecondDeriv_interior_eq_zero_iff`,
  `Dynamics.trailGLC_nonneg_of_interior`, `Dynamics.trailGLC_pos_of_interior`,
  `Dynamics.trailGLC_nonneg_of_lowerBoundary`, `Dynamics.trailGLCUpperReduced`,
  `Dynamics.trailUpperDampingNumerator_eq`, `Dynamics.trailGLC_eq_trailGLCUpperReduced`,
  `Dynamics.trailGLCUpperReduced_pos_of_sin_nonpos`, `Dynamics.trailGLCUpperReduced_nonneg_iff`.

## Formalization Notes

1. **Omitted gravity term in the printed augmented Hamiltonian (`\eqref{eqn:Hamiltonian}`)**:
   the printed display omits `-β * lv * sin(α(x))` inside the velocity-costate pairing
   `lv * (ι * (f - v) - β * sin(α(x)))`, so `-∂H_printed/∂x = 0` rather than the adjoint equation
   `dlx/dt = β * lv * cos α * (dα/dx)` in `\eqref{eqn:lambdaX}`. Formalized via
   `Dynamics.printedTrailHamiltonian_neg_deriv_x_ne_adjoint` and repaired by
   `Dynamics.trailHamiltonian`.
2. **Unconditional costate sign claim (`\label{lem:lambdas}`)**: the claim that `lE(t) > 0` and
   `lQ(t) < 0` for all `t ∈ [0, 1)` fails both when the state trajectory remains strictly inside
   `0 < E(t) < 1` (`η ≡ 0`, giving `lE ≡ 0` and `lQ ≡ 0`; see
   `Dynamics.counterexample_lemma1_interior_zero`) and when the upper energy bound `E ≡ 1` carries
   positive multiplier `η > 0` up to `t = 1` (giving `lE < 0` and `lQ > 0`; see
   `Dynamics.counterexample_lemma1_upper_boundary_neg`). Repaired via the exact integral criterion
   `Dynamics.trailAdjoint_lambdaE_pos_iff` and lower-boundary sufficiency theorems.
3. **Dimensional cap symbol in `\eqref{eqn:OptimalSolution}`**: the nondimensional 5-branch control
   display writes `F` instead of `1` on the maximal-effort branch `ψ(t) > 0`; normalized to `1` in
   `Dynamics.trailCandidateControl` to match `0 ≤ f ≤ 1`.
-/

@[expose] public section

open MeasureTheory Set

namespace Papers.arxiv_2401_02919

/-! ### 1. Printed vs. true augmented Pontryagin Hamiltonian and partial derivatives -/

/-- The **printed augmented Pontryagin Hamiltonian** for the nondimensional trail-running optimal
control problem, which writes `ι * lv * (f - v)` in place of `lv * (ι * (f - v) - β * sin α)` and
therefore omits the gravitational terrain inclination term. -/
def printedTrailHamiltonian (ι κ χ φ ω f v E Q N lx lv lE lQ η : ℝ) : ℝ :=
  lx * v + ι * lv * (f - v) + lE * (κ - χ * f * v + φ * N - ω * Q) +
    lQ * (f * v) + η * E * (1 - E)

/-- Definitional unfolding of `Dynamics.printedTrailHamiltonian`. -/
lemma printedTrailHamiltonian_def (ι κ χ φ ω f v E Q N lx lv lE lQ η : ℝ) :
    printedTrailHamiltonian ι κ χ φ ω f v E Q N lx lv lE lQ η =
      lx * v + ι * lv * (f - v) + lE * (κ - χ * f * v + φ * N - ω * Q) +
        lQ * (f * v) + η * E * (1 - E) := rfl

@[simp, grind =] lemma printedTrailHamiltonian_apply (ι κ χ φ ω f v E Q N lx lv lE lQ η : ℝ) :
    printedTrailHamiltonian ι κ χ φ ω f v E Q N lx lv lE lQ η =
      lx * v + ι * lv * (f - v) + lE * (κ - χ * f * v + φ * N - ω * Q) +
        lQ * (f * v) + η * E * (1 - E) := rfl

/-- The **true augmented Pontryagin Hamiltonian** for the nondimensional drag-free trail-running
dynamics `v' = ι * (f - v) - β * sin α`, `x' = v`, `E' = κ - χ * f * v + φ * N - ω * Q`,
`Q' = f * v` with state-constraint penalty `η * E * (1 - E)`. -/
noncomputable def trailHamiltonian (ι β κ χ φ ω α f v E Q N lx lv lE lQ η : ℝ) : ℝ :=
  lx * v + lv * (ι * (f - v) - β * Real.sin α) + lE * (κ - χ * f * v + φ * N - ω * Q) +
    lQ * (f * v) + η * E * (1 - E)

/-- Definitional unfolding of `Dynamics.trailHamiltonian`. -/
lemma trailHamiltonian_def (ι β κ χ φ ω α f v E Q N lx lv lE lQ η : ℝ) :
    trailHamiltonian ι β κ χ φ ω α f v E Q N lx lv lE lQ η =
      lx * v + lv * (ι * (f - v) - β * Real.sin α) + lE * (κ - χ * f * v + φ * N - ω * Q) +
        lQ * (f * v) + η * E * (1 - E) := rfl

@[simp, grind =] lemma trailHamiltonian_apply (ι β κ χ φ ω α f v E Q N lx lv lE lQ η : ℝ) :
    trailHamiltonian ι β κ χ φ ω α f v E Q N lx lv lE lQ η =
      lx * v + lv * (ι * (f - v) - β * Real.sin α) + lE * (κ - χ * f * v + φ * N - ω * Q) +
        lQ * (f * v) + η * E * (1 - E) := rfl

/-- The true trail Hamiltonian differs from the printed Hamiltonian precisely by the gravitational
costate coupling `-β * lv * sin α`. -/
theorem trailHamiltonian_eq_printedTrailHamiltonian_sub
    (ι β κ χ φ ω α f v E Q N lx lv lE lQ η : ℝ) :
    trailHamiltonian ι β κ χ φ ω α f v E Q N lx lv lE lQ η =
      printedTrailHamiltonian ι κ χ φ ω f v E Q N lx lv lE lQ η - β * lv * Real.sin α := by
  rw [trailHamiltonian_apply, printedTrailHamiltonian_apply]; ring

/-- On a flat route (`α = 0`), `trailHamiltonian` coincides with `printedTrailHamiltonian`. -/
theorem trailHamiltonian_zero_slope (ι β κ χ φ ω α f v E Q N lx lv lE lQ η : ℝ)
    (hα : α = 0) :
    trailHamiltonian ι β κ χ φ ω α f v E Q N lx lv lE lQ η =
      printedTrailHamiltonian ι κ χ φ ω f v E Q N lx lv lE lQ η := by
  subst hα
  rw [trailHamiltonian_eq_printedTrailHamiltonian_sub, Real.sin_zero, mul_zero, sub_zero]

/-- Specialization of `trailHamiltonian_zero_slope` at `α = 0`. -/
lemma trailHamiltonian_zero (ι β κ χ φ ω f v E Q N lx lv lE lQ η : ℝ) :
    trailHamiltonian ι β κ χ φ ω 0 f v E Q N lx lv lE lQ η =
      printedTrailHamiltonian ι κ χ φ ω f v E Q N lx lv lE lQ η :=
  trailHamiltonian_zero_slope ι β κ χ φ ω 0 f v E Q N lx lv lE lQ η rfl

/-- Because `printedTrailHamiltonian` omits `α(x)`, its spatial partial derivative with respect to
position `x` vanishes identically. -/
theorem hasDerivAt_printedTrailHamiltonian_x
    (ι κ χ φ ω f v E Q N lx lv lE lQ η x : ℝ) :
    HasDerivAt (fun _ : ℝ ↦ printedTrailHamiltonian ι κ χ φ ω f v E Q N lx lv lE lQ η) 0 x :=
  hasDerivAt_const x (printedTrailHamiltonian ι κ χ φ ω f v E Q N lx lv lE lQ η)

/-- Whenever `β * lv * cos(α(x)) * α'(x) ≠ 0`, the negative spatial derivative of
`printedTrailHamiltonian` fails to equal the costate right-hand side `β * lv * cos(α(x)) * α'(x)`.
-/
theorem printedTrailHamiltonian_neg_deriv_x_ne_adjoint
    (ι β κ χ φ ω f v E Q N lx lv lE lQ η x : ℝ) (α α' : ℝ → ℝ)
    (hne : β * lv * Real.cos (α x) * α' x ≠ 0) :
    -deriv (fun _ : ℝ ↦ printedTrailHamiltonian ι κ χ φ ω f v E Q N lx lv lE lQ η) x ≠
      β * lv * Real.cos (α x) * α' x := by
  rw [(hasDerivAt_printedTrailHamiltonian_x ι κ χ φ ω f v E Q N lx lv lE lQ η x).deriv, neg_zero]
  exact hne.symm

/-- Concrete witness (`α = id`, `x = 0`, `β = 1`, `lv = 1`) refuting compatibility between
`printedTrailHamiltonian` and the position costate equation `lx' = β * lv * cos(α(x)) * α'(x)`. -/
theorem exists_printedTrailHamiltonian_neg_deriv_x_ne_adjoint
    (ι κ χ φ ω f v E Q N lx lE lQ η : ℝ) :
    ∃ (α : ℝ → ℝ) (x β lv : ℝ),
      HasDerivAt α 1 x ∧
        -deriv (fun _ : ℝ ↦ printedTrailHamiltonian ι κ χ φ ω f v E Q N lx lv lE lQ η) x ≠
          β * lv * Real.cos (α x) * 1 := by
  refine ⟨id, 0, 1, 1, hasDerivAt_id 0, ?_⟩
  apply printedTrailHamiltonian_neg_deriv_x_ne_adjoint _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 0 id
    (fun _ ↦ 1)
  simp only [id_eq, Real.cos_zero, mul_one]
  exact one_ne_zero

/-- Spatial partial derivative of `trailHamiltonian` along a differentiable terrain slope profile
`α : ℝ → ℝ` with derivative `α'` at `x`. -/
theorem hasDerivAt_trailHamiltonian_x
    (ι β κ χ φ ω f v E Q N lx lv lE lQ η x α' : ℝ) {α : ℝ → ℝ}
    (hα : HasDerivAt α α' x) :
    HasDerivAt (fun y ↦ trailHamiltonian ι β κ χ φ ω (α y) f v E Q N lx lv lE lQ η)
      (-β * lv * Real.cos (α x) * α') x := by
  have hsin : HasDerivAt (fun y ↦ Real.sin (α y)) (Real.cos (α x) * α') x :=
    (Real.hasDerivAt_sin (α x)).comp x hα
  have hsub : HasDerivAt
      (fun y ↦ printedTrailHamiltonian ι κ χ φ ω f v E Q N lx lv lE lQ η -
        β * lv * Real.sin (α y))
      (0 - β * lv * (Real.cos (α x) * α')) x :=
    (hasDerivAt_const x _).sub (hsin.const_mul (β * lv))
  convert hsub using 1
  · ext y
    exact trailHamiltonian_eq_printedTrailHamiltonian_sub
      ι β κ χ φ ω (α y) f v E Q N lx lv lE lQ η
  · ring

/-- Negative spatial derivative `-∂H/∂x = β * lv * cos(α(x)) * α'` of `trailHamiltonian`, matching
the position costate differential equation. -/
theorem neg_deriv_trailHamiltonian_x
    (ι β κ χ φ ω f v E Q N lx lv lE lQ η x α' : ℝ) {α : ℝ → ℝ}
    (hα : HasDerivAt α α' x) :
    -deriv (fun y ↦ trailHamiltonian ι β κ χ φ ω (α y) f v E Q N lx lv lE lQ η) x =
      β * lv * Real.cos (α x) * α' := by
  rw [(hasDerivAt_trailHamiltonian_x ι β κ χ φ ω f v E Q N lx lv lE lQ η x α' hα).deriv]; ring

/-- Velocity partial derivative of `trailHamiltonian` with respect to `v`. -/
theorem hasDerivAt_trailHamiltonian_v
    (ι β κ χ φ ω α f v E Q N lx lv lE lQ η : ℝ) :
    HasDerivAt (fun y ↦ trailHamiltonian ι β κ χ φ ω α f y E Q N lx lv lE lQ η)
      (-(ι * lv + χ * lE * f - lQ * f - lx)) v := by
  have hlin : HasDerivAt
      (fun y ↦ (lx - ι * lv - χ * lE * f + lQ * f) * y +
        (lv * (ι * f - β * Real.sin α) + lE * (κ + φ * N - ω * Q) + η * E * (1 - E)))
      ((lx - ι * lv - χ * lE * f + lQ * f) * 1 + 0) v :=
    ((hasDerivAt_id v).const_mul _).add (hasDerivAt_const v _)
  convert hlin using 1
  · ext y
    rw [trailHamiltonian_apply]; ring
  · ring

/-- Negative velocity derivative `-∂H/∂v = ι * lv + χ * lE * f - lQ * f - lx` of
`trailHamiltonian`, matching the velocity costate differential equation. -/
theorem neg_deriv_trailHamiltonian_v
    (ι β κ χ φ ω α f v E Q N lx lv lE lQ η : ℝ) :
    -deriv (fun y ↦ trailHamiltonian ι β κ χ φ ω α f y E Q N lx lv lE lQ η) v =
      ι * lv + χ * lE * f - lQ * f - lx := by
  rw [(hasDerivAt_trailHamiltonian_v ι β κ χ φ ω α f v E Q N lx lv lE lQ η).deriv, neg_neg]

/-- Energy partial derivative of `trailHamiltonian` with respect to `E`. -/
theorem hasDerivAt_trailHamiltonian_E
    (ι β κ χ φ ω α f v E Q N lx lv lE lQ η : ℝ) :
    HasDerivAt (fun y ↦ trailHamiltonian ι β κ χ φ ω α f v y Q N lx lv lE lQ η)
      (-(η * (2 * E - 1))) E := by
  have hquad : HasDerivAt
      (fun y ↦ (lx * v + lv * (ι * (f - v) - β * Real.sin α) +
          lE * (κ - χ * f * v + φ * N - ω * Q) + lQ * (f * v)) +
        (η * y - η * (y * y)))
      (0 + (η * 1 - η * (1 * E + E * 1))) E :=
    (hasDerivAt_const E _).add
      (((hasDerivAt_id E).const_mul η).sub (((hasDerivAt_id E).mul (hasDerivAt_id E)).const_mul η))
  convert hquad using 1
  · ext y
    rw [trailHamiltonian_apply]; ring
  · ring

/-- Negative energy derivative `-∂H/∂E = η * (2 * E - 1)` of `trailHamiltonian`, matching the
energy costate differential equation. -/
theorem neg_deriv_trailHamiltonian_E
    (ι β κ χ φ ω α f v E Q N lx lv lE lQ η : ℝ) :
    -deriv (fun y ↦ trailHamiltonian ι β κ χ φ ω α f v y Q N lx lv lE lQ η) E =
      η * (2 * E - 1) := by
  rw [(hasDerivAt_trailHamiltonian_E ι β κ χ φ ω α f v E Q N lx lv lE lQ η).deriv, neg_neg]

/-- Fatigue partial derivative of `trailHamiltonian` with respect to `Q`. -/
theorem hasDerivAt_trailHamiltonian_Q
    (ι β κ χ φ ω α f v E Q N lx lv lE lQ η : ℝ) :
    HasDerivAt (fun y ↦ trailHamiltonian ι β κ χ φ ω α f v E y N lx lv lE lQ η)
      (-(ω * lE)) Q := by
  have hlin : HasDerivAt
      (fun y ↦ (-(ω * lE)) * y +
        (lx * v + lv * (ι * (f - v) - β * Real.sin α) +
          lE * (κ - χ * f * v + φ * N) + lQ * (f * v) + η * E * (1 - E)))
      ((-(ω * lE)) * 1 + 0) Q :=
    ((hasDerivAt_id Q).const_mul _).add (hasDerivAt_const Q _)
  convert hlin using 1
  · ext y
    rw [trailHamiltonian_apply]; ring
  · ring

/-- Negative fatigue derivative `-∂H/∂Q = ω * lE` of `trailHamiltonian`, matching the fatigue
costate differential equation. -/
theorem neg_deriv_trailHamiltonian_Q
    (ι β κ χ φ ω α f v E Q N lx lv lE lQ η : ℝ) :
    -deriv (fun y ↦ trailHamiltonian ι β κ χ φ ω α f v E y N lx lv lE lQ η) Q = ω * lE := by
  rw [(hasDerivAt_trailHamiltonian_Q ι β κ χ φ ω α f v E Q N lx lv lE lQ η).deriv, neg_neg]

/-! ### 2. Complementarity, adjoint ODE system, terminal conditions, and flat-route `lx ≡ 1` -/

/-- Complementary slackness and multiplier nonnegativity `0 ≤ η(t)` and
`η(t) * (E(t) - E(t)^2) = 0` on a time set `S` for the state constraint `0 ≤ E(t) ≤ 1`. -/
def IsTrailComplementarityOn (S : Set ℝ) (E η : ℝ → ℝ) : Prop :=
  ∀ t ∈ S, 0 ≤ η t ∧ η t * (E t - E t ^ 2) = 0

/-- Definitional unfolding of `Dynamics.IsTrailComplementarityOn`. -/
lemma isTrailComplementarityOn_def (S : Set ℝ) (E η : ℝ → ℝ) :
    IsTrailComplementarityOn S E η = (∀ t ∈ S, 0 ≤ η t ∧ η t * (E t - E t ^ 2) = 0) := rfl

@[simp, grind =] lemma isTrailComplementarityOn_iff {S : Set ℝ} {E η : ℝ → ℝ} :
    IsTrailComplementarityOn S E η ↔ ∀ t ∈ S, 0 ≤ η t ∧ η t * (E t - E t ^ 2) = 0 := Iff.rfl

/-- Pointwise multiplier nonnegativity from `IsTrailComplementarityOn`. -/
theorem IsTrailComplementarityOn.eta_nonneg {S : Set ℝ} {E η : ℝ → ℝ}
    (h : IsTrailComplementarityOn S E η) {t : ℝ} (ht : t ∈ S) : 0 ≤ η t :=
  (h t ht).1

/-- Pointwise quadratic complementary slackness `η t * (E t - E t ^ 2) = 0`. -/
theorem IsTrailComplementarityOn.mul_sub_sq_eq_zero {S : Set ℝ} {E η : ℝ → ℝ}
    (h : IsTrailComplementarityOn S E η) {t : ℝ} (ht : t ∈ S) :
    η t * (E t - E t ^ 2) = 0 :=
  (h t ht).2

/-- Factored complementary slackness `η t * E t * (1 - E t) = 0` matching the penalty term in
`trailHamiltonian`. -/
theorem IsTrailComplementarityOn.mul_one_sub_eq_zero {S : Set ℝ} {E η : ℝ → ℝ}
    (h : IsTrailComplementarityOn S E η) {t : ℝ} (ht : t ∈ S) :
    η t * E t * (1 - E t) = 0 := by
  calc
    η t * E t * (1 - E t) = η t * (E t - E t ^ 2) := by ring
    _ = 0 := h.mul_sub_sq_eq_zero ht

/-- Whenever the state constraint is strictly inactive (`0 < E t` and `E t < 1`), complementary
slackness forces `η t = 0`. -/
theorem IsTrailComplementarityOn.eta_eq_zero_of_lt {S : Set ℝ} {E η : ℝ → ℝ}
    (h : IsTrailComplementarityOn S E η) {t : ℝ} (ht : t ∈ S)
    (h0 : 0 < E t) (h1 : E t < 1) : η t = 0 := by
  have hprod : E t - E t ^ 2 ≠ 0 := by
    have hpos : 0 < E t * (1 - E t) := mul_pos h0 (sub_pos.mpr h1)
    intro hzero
    have : E t * (1 - E t) = 0 := by linear_combination hzero
    exact hpos.ne' this
  exact (mul_eq_zero.mp (h.mul_sub_sq_eq_zero ht)).resolve_right hprod

/-- Whenever the upper energy bound is inactive (`E t < 1`), complementary slackness forces
`η t * E t = 0` and reduces `η t * (1 - 2 * E t)` to `η t`. -/
theorem IsTrailComplementarityOn.mul_one_sub_two_eq_eta_of_lt_one {S : Set ℝ} {E η : ℝ → ℝ}
    (h : IsTrailComplementarityOn S E η) {t : ℝ} (ht : t ∈ S) (h1 : E t < 1) :
    η t * (1 - 2 * E t) = η t := by
  have hsub : 1 - E t ≠ 0 := sub_ne_zero.mpr h1.ne'
  have hηE : η t * E t = 0 := (mul_eq_zero.mp (h.mul_one_sub_eq_zero ht)).resolve_right hsub
  linear_combination -2 * hηE

/-- Restriction of `IsTrailComplementarityOn` to a subset. -/
theorem IsTrailComplementarityOn.mono {S₁ S₂ : Set ℝ} {E η : ℝ → ℝ}
    (hsub : S₁ ⊆ S₂) (h : IsTrailComplementarityOn S₂ E η) :
    IsTrailComplementarityOn S₁ E η :=
  fun t ht ↦ h t (hsub ht)

/-- Along any pair `(E, η)` satisfying `IsTrailComplementarityOn`, the state-constraint penalty
term in `trailHamiltonian` vanishes. -/
theorem trailHamiltonian_of_complementarity {S : Set ℝ} {E η : ℝ → ℝ}
    (h : IsTrailComplementarityOn S E η) {t : ℝ} (ht : t ∈ S)
    (ι β κ χ φ ω α f v Q N lx lv lE lQ : ℝ) :
    trailHamiltonian ι β κ χ φ ω α f v (E t) Q N lx lv lE lQ (η t) =
      lx * v + lv * (ι * (f - v) - β * Real.sin α) + lE * (κ - χ * f * v + φ * N - ω * Q) +
        lQ * (f * v) := by
  rw [trailHamiltonian_apply, h.mul_one_sub_eq_zero ht, add_zero]

/-- The four-component **trail-running adjoint differential system** on a time domain `S` along a
spatial inclination profile `α` with spatial derivative `α'` evaluated at `x(t)`. -/
def IsTrailAdjointOn (S : Set ℝ) (ι β χ ω : ℝ) (α α' x f E η lx lv lE lQ : ℝ → ℝ) : Prop :=
  ∀ t ∈ S,
    HasDerivWithinAt lx (β * lv t * Real.cos (α (x t)) * α' (x t)) S t ∧
      HasDerivWithinAt lv (ι * lv t + χ * lE t * f t - lQ t * f t - lx t) S t ∧
      HasDerivWithinAt lE (η t * (2 * E t - 1)) S t ∧
      HasDerivWithinAt lQ (ω * lE t) S t

/-- Definitional unfolding of `Dynamics.IsTrailAdjointOn`. -/
lemma isTrailAdjointOn_def (S : Set ℝ) (ι β χ ω : ℝ) (α α' x f E η lx lv lE lQ : ℝ → ℝ) :
    IsTrailAdjointOn S ι β χ ω α α' x f E η lx lv lE lQ =
      (∀ t ∈ S,
        HasDerivWithinAt lx (β * lv t * Real.cos (α (x t)) * α' (x t)) S t ∧
          HasDerivWithinAt lv (ι * lv t + χ * lE t * f t - lQ t * f t - lx t) S t ∧
          HasDerivWithinAt lE (η t * (2 * E t - 1)) S t ∧
          HasDerivWithinAt lQ (ω * lE t) S t) := rfl

@[simp, grind =]
lemma isTrailAdjointOn_iff {S : Set ℝ} {ι β χ ω : ℝ} {α α' x f E η lx lv lE lQ : ℝ → ℝ} :
    IsTrailAdjointOn S ι β χ ω α α' x f E η lx lv lE lQ ↔
      ∀ t ∈ S,
        HasDerivWithinAt lx (β * lv t * Real.cos (α (x t)) * α' (x t)) S t ∧
          HasDerivWithinAt lv (ι * lv t + χ * lE t * f t - lQ t * f t - lx t) S t ∧
          HasDerivWithinAt lE (η t * (2 * E t - 1)) S t ∧
          HasDerivWithinAt lQ (ω * lE t) S t := Iff.rfl

/-- Extract the `lx` costate derivative from `IsTrailAdjointOn`. -/
theorem IsTrailAdjointOn.lambdaX {S : Set ℝ} {ι β χ ω : ℝ} {α α' x f E η lx lv lE lQ : ℝ → ℝ}
    (h : IsTrailAdjointOn S ι β χ ω α α' x f E η lx lv lE lQ) {t : ℝ} (ht : t ∈ S) :
    HasDerivWithinAt lx (β * lv t * Real.cos (α (x t)) * α' (x t)) S t :=
  (h t ht).1

/-- Extract the `lv` costate derivative from `IsTrailAdjointOn`. -/
theorem IsTrailAdjointOn.lambdaV {S : Set ℝ} {ι β χ ω : ℝ} {α α' x f E η lx lv lE lQ : ℝ → ℝ}
    (h : IsTrailAdjointOn S ι β χ ω α α' x f E η lx lv lE lQ) {t : ℝ} (ht : t ∈ S) :
    HasDerivWithinAt lv (ι * lv t + χ * lE t * f t - lQ t * f t - lx t) S t :=
  (h t ht).2.1

/-- Extract the `lE` costate derivative from `IsTrailAdjointOn`. -/
theorem IsTrailAdjointOn.lambdaE {S : Set ℝ} {ι β χ ω : ℝ} {α α' x f E η lx lv lE lQ : ℝ → ℝ}
    (h : IsTrailAdjointOn S ι β χ ω α α' x f E η lx lv lE lQ) {t : ℝ} (ht : t ∈ S) :
    HasDerivWithinAt lE (η t * (2 * E t - 1)) S t :=
  (h t ht).2.2.1

/-- Extract the `lQ` costate derivative from `IsTrailAdjointOn`. -/
theorem IsTrailAdjointOn.lambdaQ {S : Set ℝ} {ι β χ ω : ℝ} {α α' x f E η lx lv lE lQ : ℝ → ℝ}
    (h : IsTrailAdjointOn S ι β χ ω α α' x f E η lx lv lE lQ) {t : ℝ} (ht : t ∈ S) :
    HasDerivWithinAt lQ (ω * lE t) S t :=
  (h t ht).2.2.2

/-- Transversality terminal conditions `lx(1) = 1`, `lv(1) = 0`, `lE(1) = 0`, `lQ(1) = 0` for
maximizing terminal distance `x(1)` with free final velocity, energy, and fatigue. -/
def IsTrailAdjointTerminal (lx lv lE lQ : ℝ → ℝ) : Prop :=
  lx 1 = 1 ∧ lv 1 = 0 ∧ lE 1 = 0 ∧ lQ 1 = 0

/-- Definitional unfolding of `Dynamics.IsTrailAdjointTerminal`. -/
lemma isTrailAdjointTerminal_def (lx lv lE lQ : ℝ → ℝ) :
    IsTrailAdjointTerminal lx lv lE lQ = (lx 1 = 1 ∧ lv 1 = 0 ∧ lE 1 = 0 ∧ lQ 1 = 0) := rfl

@[simp, grind =] lemma isTrailAdjointTerminal_iff {lx lv lE lQ : ℝ → ℝ} :
    IsTrailAdjointTerminal lx lv lE lQ ↔ lx 1 = 1 ∧ lv 1 = 0 ∧ lE 1 = 0 ∧ lQ 1 = 0 := Iff.rfl

/-- Along any route with vanishing spatial slope derivative `α'(x(t)) = 0` on `[0, 1]`, any
solution of `IsTrailAdjointOn (Icc 0 1)` with `lx 1 = 1` satisfies `lx t = 1` for all
`t ∈ [0, 1]`. -/
theorem trailAdjoint_lambdaX_eq_one_of_alpha_deriv_zero
    {ι β χ ω : ℝ} {α α' x f E η lx lv lE lQ : ℝ → ℝ}
    (hadj : IsTrailAdjointOn (Icc 0 1) ι β χ ω α α' x f E η lx lv lE lQ)
    (hα' : ∀ t ∈ Icc (0 : ℝ) 1, α' (x t) = 0)
    (hx1 : lx 1 = 1) :
    ∀ t ∈ Icc (0 : ℝ) 1, lx t = 1 := by
  have hzero : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt lx 0 (Icc 0 1) s := by
    intro s hs
    have hds := hadj.lambdaX hs
    rwa [hα' s hs, mul_zero] at hds
  have hcont : ContinuousOn lx (Icc 0 1) :=
    fun s hs ↦ (hzero s hs).continuousWithinAt
  intro t ht
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · exact hx1
  · have hcont_sub : ContinuousOn lx (Icc t 1) :=
      hcont.mono (Icc_subset_Icc_left ht.1)
    have hderiv_sub : ∀ s ∈ Ioo t 1, HasDerivAt lx 0 s := by
      intro s hs
      have hs01 : s ∈ Ioo (0 : ℝ) 1 := ⟨ lt_of_le_of_lt ht.1 hs.1, hs.2 ⟩
      exact (hzero s (Ioo_subset_Icc_self hs01)).hasDerivAt (Icc_mem_nhds hs01.1 hs01.2)
    obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope lx (fun _ ↦ 0) hlt hcont_sub hderiv_sub
    have hsub_ne : (1 : ℝ) - t ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have hdiff : lx 1 - lx t = 0 := (div_eq_zero_iff.mp hc.symm).resolve_right hsub_ne
    linarith

/-- Specialization of `trailAdjoint_lambdaX_eq_one_of_alpha_deriv_zero` to constant-slope routes
(`∀ z, α' z = 0`) under `IsTrailAdjointTerminal`. -/
theorem trailAdjoint_lambdaX_eq_one_of_flat
    {ι β χ ω : ℝ} {α α' x f E η lx lv lE lQ : ℝ → ℝ}
    (hadj : IsTrailAdjointOn (Icc 0 1) ι β χ ω α α' x f E η lx lv lE lQ)
    (hflat : ∀ z : ℝ, α' z = 0)
    (hterm : IsTrailAdjointTerminal lx lv lE lQ) :
    ∀ t ∈ Icc (0 : ℝ) 1, lx t = 1 :=
  trailAdjoint_lambdaX_eq_one_of_alpha_deriv_zero hadj (fun t _ ↦ hflat (x t)) hterm.1

/-! ### 3. Costate backward integrals, Erratum 3 counterexamples, and repaired positivity -/

/-- **Backward integral representation of the energy costate `lE`.** If `lE` is continuous on
`[0, 1]`, vanishes at `t = 1`, and satisfies `lE'(s) = η(s) * (2 * E(s) - 1)` outside a finite
breakpoint set `F`, then `lE(t) = ∫ s in t..1, η(s) * (1 - 2 * E(s))` for all `t ∈ [0, 1]`. -/
theorem trailAdjoint_lambdaE_eq_integral
    {E η lE : ℝ → ℝ} {F : Finset ℝ}
    (hcont : ContinuousOn lE (Icc 0 1))
    (h1 : lE 1 = 0)
    (hderiv : ∀ s ∈ Ioo (0 : ℝ) 1 \ (F : Set ℝ), HasDerivAt lE (η s * (2 * E s - 1)) s)
    (hint : IntervalIntegrable (fun s ↦ η s * (2 * E s - 1)) volume 0 1) :
    ∀ t ∈ Icc (0 : ℝ) 1, lE t = ∫ s in t..1, η s * (1 - 2 * E s) := by
  intro t ht
  have huIcc : uIcc t 1 ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le ht.2, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_left ht.1
  have hcont_t : ContinuousOn lE (uIcc t 1) := by
    rw [uIcc_of_le ht.2]
    exact hcont.mono (Icc_subset_Icc_left ht.1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := F) hcont_t
    (fun s hs ↦ by
      rw [min_eq_left ht.2, max_eq_right ht.2] at hs
      exact hderiv s ⟨⟨lt_of_le_of_lt ht.1 hs.1.1, hs.1.2⟩, hs.2⟩)
    (hint.mono_set huIcc)
  rw [h1, zero_sub] at hftc
  have hneg : -(∫ s in t..1, η s * (2 * E s - 1)) = ∫ s in t..1, η s * (1 - 2 * E s) := by
    rw [← intervalIntegral.integral_neg]
    congr 1 with s
    ring
  linarith

/-- **Backward integral representation of the fatigue costate `lQ`.** If `lQ` is continuous on
`[0, 1]`, vanishes at `t = 1`, and satisfies `lQ'(s) = ω * lE(s)` outside a finite breakpoint set
`F` for an interval-integrable energy costate `lE`, then `lQ(t) = -ω * ∫ s in t..1, lE(s)` on
`[0, 1]`. -/
theorem trailAdjoint_lambdaQ_eq_neg_mul_integral
    {ω : ℝ} {lE lQ : ℝ → ℝ} {F : Finset ℝ}
    (hcont : ContinuousOn lQ (Icc 0 1))
    (h1 : lQ 1 = 0)
    (hderiv : ∀ s ∈ Ioo (0 : ℝ) 1 \ (F : Set ℝ), HasDerivAt lQ (ω * lE s) s)
    (hint : IntervalIntegrable lE volume 0 1) :
    ∀ t ∈ Icc (0 : ℝ) 1, lQ t = -ω * ∫ s in t..1, lE s := by
  intro t ht
  have huIcc : uIcc t 1 ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le ht.2, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_left ht.1
  have hcont_t : ContinuousOn lQ (uIcc t 1) := by
    rw [uIcc_of_le ht.2]
    exact hcont.mono (Icc_subset_Icc_left ht.1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := F) hcont_t
    (fun s hs ↦ by
      rw [min_eq_left ht.2, max_eq_right ht.2] at hs
      exact hderiv s ⟨⟨lt_of_le_of_lt ht.1 hs.1.1, hs.1.2⟩, hs.2⟩)
    ((hint.const_mul ω).mono_set huIcc)
  rw [h1, zero_sub, intervalIntegral.integral_const_mul] at hftc; linarith

/-- **Interior-trajectory counterexample to unconditional costate positivity.** Along any
trajectory whose energy remains strictly inside `(0, 1)` on `[0, 1]`, complementary slackness
forces `η ≡ 0`, and therefore `lE ≡ 0` and `lQ ≡ 0` across all of `[0, 1]`, refuting `0 < lE(t)`
and `lQ(t) < 0` on `[0, 1)`. -/
theorem counterexample_lemma1_interior_zero
    {ω : ℝ} {E η lE lQ : ℝ → ℝ} {F : Finset ℝ}
    (hE : ∀ t ∈ Icc (0 : ℝ) 1, E t ∈ Ioo (0 : ℝ) 1)
    (hcomp : IsTrailComplementarityOn (Icc 0 1) E η)
    (hlE_cont : ContinuousOn lE (Icc 0 1)) (hlE1 : lE 1 = 0)
    (hlE_deriv : ∀ s ∈ Ioo (0 : ℝ) 1 \ (F : Set ℝ), HasDerivAt lE (η s * (2 * E s - 1)) s)
    (hlQ_cont : ContinuousOn lQ (Icc 0 1)) (hlQ1 : lQ 1 = 0)
    (hlQ_deriv : ∀ s ∈ Ioo (0 : ℝ) 1 \ (F : Set ℝ), HasDerivAt lQ (ω * lE s) s) :
    ∀ t ∈ Icc (0 : ℝ) 1, η t = 0 ∧ lE t = 0 ∧ lQ t = 0 := by
  have hη0 : ∀ s ∈ Icc (0 : ℝ) 1, η s = 0 :=
    fun s hs ↦ hcomp.eta_eq_zero_of_lt hs (hE s hs).1 (hE s hs).2
  have hintE : IntervalIntegrable (fun s ↦ η s * (2 * E s - 1)) volume 0 1 := by
    refine intervalIntegrable_const (c := (0 : ℝ)).congr ?_
    intro s hs
    rw [uIoc_of_le zero_le_one] at hs
    dsimp only
    rw [hη0 s (Ioc_subset_Icc_self hs), zero_mul]
  have hlE0 : ∀ t ∈ Icc (0 : ℝ) 1, lE t = 0 := by
    intro t ht
    rw [trailAdjoint_lambdaE_eq_integral hlE_cont hlE1 hlE_deriv hintE t ht]
    have hcongr : EqOn (fun s ↦ η s * (1 - 2 * E s)) (fun _ ↦ (0 : ℝ)) (uIcc t 1) := by
      intro s hs
      rw [uIcc_of_le ht.2] at hs
      dsimp only
      rw [hη0 s ⟨le_trans ht.1 hs.1, hs.2⟩, zero_mul]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  have hintQ : IntervalIntegrable lE volume 0 1 := by
    refine intervalIntegrable_const (c := (0 : ℝ)).congr ?_
    intro s hs
    rw [uIoc_of_le zero_le_one] at hs
    exact (hlE0 s (Ioc_subset_Icc_self hs)).symm
  have hlQ0 : ∀ t ∈ Icc (0 : ℝ) 1, lQ t = 0 := by
    intro t ht
    rw [trailAdjoint_lambdaQ_eq_neg_mul_integral hlQ_cont hlQ1 hlQ_deriv hintQ t ht]
    have hcongr : EqOn lE (fun _ ↦ (0 : ℝ)) (uIcc t 1) := by
      intro s hs
      rw [uIcc_of_le ht.2] at hs
      exact hlE0 s ⟨le_trans ht.1 hs.1, hs.2⟩
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero, mul_zero]
  exact fun t ht ↦ ⟨hη0 t ht, hlE0 t ht, hlQ0 t ht⟩

/-- **Upper-boundary counterexample to unconditional costate positivity.** For `E ≡ 1` and `η ≡ 1`
with `0 < ω`, complementary slackness and the smooth terminal-value adjoint equations hold with
`lE(t) = -(1 - t) < 0` and `lQ(t) = ω * (1 - t)^2 / 2 > 0` for every `t ∈ [0, 1)`, reversing both
claimed costate signs everywhere on `[0, 1)`. -/
theorem counterexample_lemma1_upper_boundary_neg {ω : ℝ} (hω : 0 < ω) :
    let E : ℝ → ℝ := fun _ ↦ 1
    let η : ℝ → ℝ := fun _ ↦ 1
    let lE : ℝ → ℝ := fun t ↦ -(1 - t)
    let lQ : ℝ → ℝ := fun t ↦ ω * (1 - t) ^ 2 / 2
    IsTrailComplementarityOn (Icc 0 1) E η ∧
      lE 1 = 0 ∧ lQ 1 = 0 ∧
      (∀ t : ℝ, HasDerivAt lE (η t * (2 * E t - 1)) t) ∧
      (∀ t : ℝ, HasDerivAt lQ (ω * lE t) t) ∧
      ∀ t ∈ Ico (0 : ℝ) 1, lE t < 0 ∧ 0 < lQ t := by
  refine ⟨?_, by ring, by ring, ?_, ?_, ?_⟩
  · intro t _
    exact ⟨zero_le_one, by ring⟩
  · intro t
    convert (hasDerivAt_id t).sub_const (1 : ℝ) using 1
    · ext s; simp only [id_eq]; ring
    · ring
  · intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t) using 1
      · ext s; rfl
      · ring
    have h2 : HasDerivAt (fun s : ℝ ↦ ω * ((1 - s) * (1 - s)) * (1 / 2))
        (ω * ((-1) * (1 - t) + (1 - t) * (-1)) * (1 / 2)) t :=
      (((h1.mul h1).const_mul ω).mul_const (1 / 2))
    convert h2 using 1
    · ext s; ring
    · ring
  · intro t ht
    have hpos : 0 < 1 - t := sub_pos.mpr ht.2
    exact ⟨neg_lt_zero.mpr hpos, div_pos (mul_pos hω (sq_pos_of_pos hpos)) two_pos⟩

/-- **Sharp integral characterization of `lE > 0` on `[0, 1)`.** Under the backward integral
hypotheses on `lE`, strict positivity `0 < lE(t)` for all `t ∈ [0, 1)` holds if and only if
`0 < ∫ s in t..1, η(s) * (1 - 2 * E(s))` for all `t ∈ [0, 1)`. -/
theorem trailAdjoint_lambdaE_pos_iff
    {E η lE : ℝ → ℝ} {F : Finset ℝ}
    (hcont : ContinuousOn lE (Icc 0 1))
    (h1 : lE 1 = 0)
    (hderiv : ∀ s ∈ Ioo (0 : ℝ) 1 \ (F : Set ℝ), HasDerivAt lE (η s * (2 * E s - 1)) s)
    (hint : IntervalIntegrable (fun s ↦ η s * (2 * E s - 1)) volume 0 1) :
    (∀ t ∈ Ico (0 : ℝ) 1, 0 < lE t) ↔
      ∀ t ∈ Ico (0 : ℝ) 1, 0 < ∫ s in t..1, η s * (1 - 2 * E s) := by
  have hrep := trailAdjoint_lambdaE_eq_integral hcont h1 hderiv hint
  constructor <;> intro h t ht
  · rw [← hrep t (Ico_subset_Icc_self ht)]
    exact h t ht
  · rw [hrep t (Ico_subset_Icc_self ht)]
    exact h t ht

/-- **Repaired `lE > 0` criterion without upper-boundary activation (continuous multiplier).** If
`E(s) < 1` across `[0, 1]`, `(E, η)` satisfies `IsTrailComplementarityOn (Icc 0 1)`, `η` is
continuous on `[0, 1]`, and every `(t, 1)` contains a point where `0 < η(s)`, then `0 < lE(t)` for
every `t ∈ [0, 1)`. -/
theorem trailAdjoint_lambdaE_pos_of_lt_one
    {E η lE : ℝ → ℝ} {F : Finset ℝ}
    (hcomp : IsTrailComplementarityOn (Icc 0 1) E η)
    (hE1 : ∀ s ∈ Icc (0 : ℝ) 1, E s < 1)
    (hη_cont : ContinuousOn η (Icc 0 1))
    (hlE_cont : ContinuousOn lE (Icc 0 1))
    (hlE1 : lE 1 = 0)
    (hderiv : ∀ s ∈ Ioo (0 : ℝ) 1 \ (F : Set ℝ), HasDerivAt lE (η s * (2 * E s - 1)) s)
    (hactive : ∀ t ∈ Ico (0 : ℝ) 1, ∃ s ∈ Ioo t 1, 0 < η s) :
    ∀ t ∈ Ico (0 : ℝ) 1, 0 < lE t := by
  have hsimp_pos : EqOn (fun s ↦ η s * (1 - 2 * E s)) η (Icc 0 1) :=
    fun s hs ↦ hcomp.mul_one_sub_two_eq_eta_of_lt_one hs (hE1 s hs)
  have hsimp_neg : EqOn (fun s ↦ η s * (2 * E s - 1)) (fun s ↦ -η s) (Icc 0 1) := by
    intro s hs
    have := hsimp_pos hs
    linarith
  have hint : IntervalIntegrable (fun s ↦ η s * (2 * E s - 1)) volume 0 1 := by
    refine hη_cont.neg.intervalIntegrable_of_Icc zero_le_one |>.congr ?_
    intro s hs
    rw [uIoc_of_le zero_le_one] at hs
    exact (hsimp_neg (Ioc_subset_Icc_self hs)).symm
  rw [trailAdjoint_lambdaE_pos_iff hlE_cont hlE1 hderiv hint]
  intro t ht
  have hsub : Icc t 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left ht.1
  have huIcc : EqOn (fun s ↦ η s * (1 - 2 * E s)) η (uIcc t 1) := by
    rw [uIcc_of_le ht.2.le]
    exact hsimp_pos.mono hsub
  rw [intervalIntegral.integral_congr huIcc]
  obtain ⟨s₀, hs₀, hη_pos⟩ := hactive t ht
  exact intervalIntegral.integral_pos ht.2 (hη_cont.mono hsub)
    (fun s hs ↦ hcomp.eta_nonneg (hsub (Ioc_subset_Icc_self hs)))
    ⟨s₀, Ioo_subset_Icc_self hs₀, hη_pos⟩

/-- **Repaired `lE > 0` criterion for piecewise-continuous multipliers with a terminal zero-energy
subarc.** If `E(s) < 1` on `[0, tz]` (`tz ∈ [0, 1)`), `E(s) = 0` on `[tz, 1]`, `(E, η)` satisfies
`IsTrailComplementarityOn (Icc 0 1)`, and `η` is continuous on `[tz, 1]` and strictly positive on
`(tz, 1)`, then `0 < lE(t)` for all `t ∈ [0, 1)` even if `η` jumps at `tz`. -/
theorem trailAdjoint_lambdaE_pos_of_terminal_zero_subarc
    {tz : ℝ} {E η lE : ℝ → ℝ} {F : Finset ℝ}
    (htz : tz ∈ Ico (0 : ℝ) 1)
    (hcomp : IsTrailComplementarityOn (Icc 0 1) E η)
    (hE_lt : ∀ s ∈ Icc (0 : ℝ) tz, E s < 1)
    (hE_zero : ∀ s ∈ Icc tz 1, E s = 0)
    (hη_cont : ContinuousOn η (Icc tz 1))
    (hη_pos : ∀ s ∈ Ioo tz 1, 0 < η s)
    (hlE_cont : ContinuousOn lE (Icc 0 1))
    (hlE1 : lE 1 = 0)
    (hderiv : ∀ s ∈ Ioo (0 : ℝ) 1 \ (F : Set ℝ), HasDerivAt lE (η s * (2 * E s - 1)) s)
    (hint : IntervalIntegrable (fun s ↦ η s * (2 * E s - 1)) volume 0 1) :
    ∀ t ∈ Ico (0 : ℝ) 1, 0 < lE t := by
  have hE1_all : ∀ s ∈ Icc (0 : ℝ) 1, E s < 1 := by
    intro s hs
    rcases le_or_gt s tz with hle | hgt
    · exact hE_lt s ⟨hs.1, hle⟩
    · rw [hE_zero s ⟨hgt.le, hs.2⟩]
      exact zero_lt_one
  have hsimp_pos : EqOn (fun s ↦ η s * (1 - 2 * E s)) η (Icc 0 1) :=
    fun s hs ↦ hcomp.mul_one_sub_two_eq_eta_of_lt_one hs (hE1_all s hs)
  have hint_pos : IntervalIntegrable (fun s ↦ η s * (1 - 2 * E s)) volume 0 1 := by
    refine hint.neg.congr ?_
    intro s _
    simp only [Pi.neg_apply]; ring
  rw [trailAdjoint_lambdaE_pos_iff hlE_cont hlE1 hderiv hint]
  intro t ht
  let a : ℝ := max t tz
  have hta : t ≤ a := le_max_left t tz
  have htza : tz ≤ a := le_max_right t tz
  have ha1 : a < 1 := max_lt ht.2 htz.2
  have ha_sub : Icc a 1 ⊆ Icc tz 1 := Icc_subset_Icc_left htza
  have ht_sub : Ioc t 1 ⊆ Icc (0 : ℝ) 1 :=
    fun s hs ↦ ⟨le_trans ht.1 hs.1.le, hs.2⟩
  have hint_t1 : IntervalIntegrable (fun s ↦ η s * (1 - 2 * E s)) volume t 1 := by
    refine hint_pos.mono_set ?_
    rw [uIcc_of_le ht.2.le, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_left ht.1
  have hmono : (∫ s in a..1, η s * (1 - 2 * E s)) ≤ ∫ s in t..1, η s * (1 - 2 * E s) := by
    refine intervalIntegral.integral_mono_interval hta ha1.le le_rfl ?_ hint_t1
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun s hs ↦ ?_)
    rw [hsimp_pos (ht_sub hs)]
    exact hcomp.eta_nonneg (ht_sub hs)
  have huIcc_a : EqOn (fun s ↦ η s * (1 - 2 * E s)) η (uIcc a 1) := by
    rw [uIcc_of_le ha1.le]
    exact hsimp_pos.mono (Icc_subset_Icc_left (le_trans htz.1 htza))
  have hpos_a : 0 < ∫ s in a..1, η s * (1 - 2 * E s) := by
    rw [intervalIntegral.integral_congr huIcc_a]
    have hmid : (a + 1) / 2 ∈ Ioo a 1 := ⟨by linarith, by linarith⟩
    exact intervalIntegral.integral_pos ha1 (hη_cont.mono ha_sub)
      (fun s hs ↦ hcomp.eta_nonneg ⟨le_trans htz.1 (le_trans htza hs.1.le), hs.2⟩)
      ⟨(a + 1) / 2, Ioo_subset_Icc_self hmid, hη_pos _ ⟨lt_of_le_of_lt htza hmid.1, hmid.2⟩⟩
  exact lt_of_lt_of_le hpos_a hmono

/-- **Repaired `lQ < 0` theorem.** Whenever `0 < ω`, `lE` is continuous on `[0, 1]` and strictly
positive on `(0, 1)`, and `lQ(t) = -ω * ∫ s in t..1, lE(s)` on `[0, 1)`, the fatigue shadow price
satisfies `lQ(t) < 0` for all `t ∈ [0, 1)`. -/
theorem trailAdjoint_lambdaQ_neg_of_lambdaE_pos
    {ω : ℝ} {lE lQ : ℝ → ℝ}
    (hω : 0 < ω)
    (hlE_cont : ContinuousOn lE (Icc 0 1))
    (hlQ_rep : ∀ t ∈ Ico (0 : ℝ) 1, lQ t = -ω * ∫ s in t..1, lE s)
    (hlE_pos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < lE s) :
    ∀ t ∈ Ico (0 : ℝ) 1, lQ t < 0 := by
  have hlE_nonneg : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ lE s := by
    have hcl : closure (Ioo (0 : ℝ) 1) = Icc 0 1 := closure_Ioo zero_ne_one
    intro s hs
    rw [← hcl] at hs
    have hne : (nhdsWithin s (Ioo (0 : ℝ) 1)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hs
    have htend : Filter.Tendsto lE (nhdsWithin s (Ioo (0 : ℝ) 1)) (nhds (lE s)) :=
      (hlE_cont s (hcl ▸ hs)).mono Ioo_subset_Icc_self
    exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun u hu ↦ (hlE_pos u hu).le)
  intro t ht
  rw [hlQ_rep t ht]
  have hmid : (t + 1) / 2 ∈ Ioo t 1 := ⟨by linarith [ht.2], by linarith [ht.2]⟩
  have hint_pos : 0 < ∫ s in t..1, lE s :=
    intervalIntegral.integral_pos ht.2 (hlE_cont.mono (Icc_subset_Icc_left ht.1))
      (fun s hs ↦ hlE_nonneg s ⟨le_trans ht.1 hs.1.le, hs.2⟩)
      ⟨(t + 1) / 2, Ioo_subset_Icc_self hmid,
        hlE_pos _ ⟨lt_of_le_of_lt ht.1 hmid.1, hmid.2⟩⟩
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hω) hint_pos

/-! ### 4. Switching function, bang-bang maximization, singular controls, and GLC -/

/-- The Pontryagin **control switching function** `ψ = ι * lv - χ * lE * v + lQ * v = ∂H/∂f`
multiplying the propulsive control `f` in `trailHamiltonian`. -/
def trailSwitching (ι χ lv lE lQ v : ℝ) : ℝ :=
  ι * lv - χ * lE * v + lQ * v

/-- Definitional unfolding of `Dynamics.trailSwitching`. -/
lemma trailSwitching_def (ι χ lv lE lQ v : ℝ) :
    trailSwitching ι χ lv lE lQ v = ι * lv - χ * lE * v + lQ * v := rfl

@[simp, grind =] lemma trailSwitching_apply (ι χ lv lE lQ v : ℝ) :
    trailSwitching ι χ lv lE lQ v = ι * lv - χ * lE * v + lQ * v := rfl

/-- Exact linearity of `trailHamiltonian` in the control `f`, expressed as a difference identity
factored through `trailSwitching`. -/
theorem trailHamiltonian_sub_eq_trailSwitching_mul
    (ι β κ χ φ ω α f fStar v E Q N lx lv lE lQ η : ℝ) :
    trailHamiltonian ι β κ χ φ ω α f v E Q N lx lv lE lQ η -
      trailHamiltonian ι β κ χ φ ω α fStar v E Q N lx lv lE lQ η =
      trailSwitching ι χ lv lE lQ v * (f - fStar) := by
  rw [trailHamiltonian_apply, trailHamiltonian_apply, trailSwitching_apply]; ring

/-- Control partial derivative `∂H/∂f = trailSwitching ι χ lv lE lQ v` of `trailHamiltonian`. -/
theorem hasDerivAt_trailHamiltonian_f
    (ι β κ χ φ ω α f v E Q N lx lv lE lQ η : ℝ) :
    HasDerivAt (fun u ↦ trailHamiltonian ι β κ χ φ ω α u v E Q N lx lv lE lQ η)
      (trailSwitching ι χ lv lE lQ v) f := by
  have hlin : HasDerivAt
      (fun u ↦ trailHamiltonian ι β κ χ φ ω α f v E Q N lx lv lE lQ η +
        trailSwitching ι χ lv lE lQ v * (u - f))
      (0 + trailSwitching ι χ lv lE lQ v * (1 - 0)) f :=
    (hasDerivAt_const f _).add (((hasDerivAt_id f).sub (hasDerivAt_const f f)).const_mul _)
  convert hlin using 1
  · ext u
    have hdiff := trailHamiltonian_sub_eq_trailSwitching_mul
      ι β κ χ φ ω α u f v E Q N lx lv lE lQ η
    linarith
  · ring

/-- When `0 < trailSwitching`, maximal propulsion `f = 1` strictly dominates every `f ∈ [0, 1)`. -/
theorem trailHamiltonian_lt_one_of_trailSwitching_pos
    {ι β κ χ φ ω α f v E Q N lx lv lE lQ η : ℝ}
    (hψ : 0 < trailSwitching ι χ lv lE lQ v) (hf : f ∈ Ico (0 : ℝ) 1) :
    trailHamiltonian ι β κ χ φ ω α f v E Q N lx lv lE lQ η <
      trailHamiltonian ι β κ χ φ ω α 1 v E Q N lx lv lE lQ η := by
  have hdiff := trailHamiltonian_sub_eq_trailSwitching_mul
    ι β κ χ φ ω α f 1 v E Q N lx lv lE lQ η
  have hneg : trailSwitching ι χ lv lE lQ v * (f - 1) < 0 :=
    mul_neg_of_pos_of_neg hψ (sub_neg.mpr hf.2)
  linarith

/-- When `0 < trailSwitching`, `f = 1` maximizes `trailHamiltonian` over `[0, 1]`. -/
theorem isMaxOn_trailHamiltonian_one_of_trailSwitching_pos
    {ι β κ χ φ ω α v E Q N lx lv lE lQ η : ℝ}
    (hψ : 0 < trailSwitching ι χ lv lE lQ v) :
    IsMaxOn (fun f ↦ trailHamiltonian ι β κ χ φ ω α f v E Q N lx lv lE lQ η) (Icc 0 1) 1 := by
  intro f hf
  rcases eq_or_lt_of_le hf.2 with rfl | hlt
  · exact le_rfl
  · exact (trailHamiltonian_lt_one_of_trailSwitching_pos hψ ⟨hf.1, hlt⟩).le

/-- When `trailSwitching < 0`, zero propulsion `f = 0` strictly dominates every `f ∈ (0, 1]`. -/
theorem trailHamiltonian_lt_zero_of_trailSwitching_neg
    {ι β κ χ φ ω α f v E Q N lx lv lE lQ η : ℝ}
    (hψ : trailSwitching ι χ lv lE lQ v < 0) (hf : f ∈ Ioc (0 : ℝ) 1) :
    trailHamiltonian ι β κ χ φ ω α f v E Q N lx lv lE lQ η <
      trailHamiltonian ι β κ χ φ ω α 0 v E Q N lx lv lE lQ η := by
  have hdiff := trailHamiltonian_sub_eq_trailSwitching_mul
    ι β κ χ φ ω α f 0 v E Q N lx lv lE lQ η
  have hneg : trailSwitching ι χ lv lE lQ v * (f - 0) < 0 :=
    mul_neg_of_neg_of_pos hψ (sub_pos.mpr hf.1)
  linarith

/-- When `trailSwitching < 0`, `f = 0` maximizes `trailHamiltonian` over `[0, 1]`. -/
theorem isMaxOn_trailHamiltonian_zero_of_trailSwitching_neg
    {ι β κ χ φ ω α v E Q N lx lv lE lQ η : ℝ}
    (hψ : trailSwitching ι χ lv lE lQ v < 0) :
    IsMaxOn (fun f ↦ trailHamiltonian ι β κ χ φ ω α f v E Q N lx lv lE lQ η) (Icc 0 1) 0 := by
  intro f hf
  rcases eq_or_lt_of_le hf.1 with h0 | hgt
  · rw [← h0]; exact le_rfl
  · exact (trailHamiltonian_lt_zero_of_trailSwitching_neg hψ ⟨hgt, hf.2⟩).le

/-- The 5-branch **candidate optimal control** selecting `0` when `ψ < 0`, `1` when `0 < ψ`, the
lower-boundary singular control `fBl` when `ψ = 0 ∧ E = 0`, the upper-boundary singular control
`fBu` when `ψ = 0 ∧ E = 1`, and the interior singular control `fInt` when `ψ = 0 ∧ 0 < E < 1`. -/
noncomputable def trailCandidateControl (ψ E fInt fBl fBu : ℝ) : ℝ :=
  if ψ < 0 then 0
  else if 0 < ψ then 1
  else if E = 0 then fBl
  else if E = 1 then fBu
  else fInt

/-- Definitional unfolding of `Dynamics.trailCandidateControl`. -/
lemma trailCandidateControl_def (ψ E fInt fBl fBu : ℝ) :
    trailCandidateControl ψ E fInt fBl fBu =
      if ψ < 0 then 0
      else if 0 < ψ then 1
      else if E = 0 then fBl
      else if E = 1 then fBu
      else fInt := rfl

@[simp, grind =] lemma trailCandidateControl_apply (ψ E fInt fBl fBu : ℝ) :
    trailCandidateControl ψ E fInt fBl fBu =
      if ψ < 0 then 0
      else if 0 < ψ then 1
      else if E = 0 then fBl
      else if E = 1 then fBu
      else fInt := rfl

/-- Negative-switching bang branch `ψ < 0` of `trailCandidateControl`. -/
theorem trailCandidateControl_of_neg {ψ : ℝ} (hψ : ψ < 0) (E fInt fBl fBu : ℝ) :
    trailCandidateControl ψ E fInt fBl fBu = 0 := by
  rw [trailCandidateControl_apply, ite_eq_left hψ]

/-- Positive-switching bang branch `0 < ψ` of `trailCandidateControl`. -/
theorem trailCandidateControl_of_pos {ψ : ℝ} (hψ : 0 < ψ) (E fInt fBl fBu : ℝ) :
    trailCandidateControl ψ E fInt fBl fBu = 1 := by
  rw [trailCandidateControl_apply, ite_eq_right (not_lt_of_gt hψ), ite_eq_left hψ]

/-- Lower-boundary singular branch `ψ = 0 ∧ E = 0` of `trailCandidateControl`. -/
theorem trailCandidateControl_of_lowerBoundary {ψ E : ℝ} (hψ : ψ = 0) (hE : E = 0)
    (fInt fBl fBu : ℝ) :
    trailCandidateControl ψ E fInt fBl fBu = fBl := by
  subst hψ; subst hE
  simp only [trailCandidateControl_apply, lt_self_iff_false, ↓reduceIte]

/-- Upper-boundary singular branch `ψ = 0 ∧ E = 1` of `trailCandidateControl`. -/
theorem trailCandidateControl_of_upperBoundary {ψ E : ℝ} (hψ : ψ = 0) (hE : E = 1)
    (fInt fBl fBu : ℝ) :
    trailCandidateControl ψ E fInt fBl fBu = fBu := by
  subst hψ; subst hE
  simp only [trailCandidateControl_apply, lt_self_iff_false, ↓reduceIte, one_ne_zero]

/-- Interior singular branch `ψ = 0 ∧ 0 < E ∧ E < 1` of `trailCandidateControl`. -/
theorem trailCandidateControl_of_interior {ψ E : ℝ} (hψ : ψ = 0) (h0 : 0 < E) (h1 : E < 1)
    (fInt fBl fBu : ℝ) :
    trailCandidateControl ψ E fInt fBl fBu = fInt := by
  subst hψ
  rw [trailCandidateControl_apply, ite_eq_right (lt_irrefl 0), ite_eq_right (lt_irrefl 0),
    ite_eq_right h0.ne', ite_eq_right h1.ne]

/-- Whenever `fInt, fBl, fBu ∈ [0, 1]`, `trailCandidateControl` lies in `[0, 1]` and maximizes
`trailHamiltonian` over `[0, 1]` across all five bang and singular branches. -/
theorem isMaxOn_trailHamiltonian_trailCandidateControl
    {ι β κ χ φ ω α v E Q N lx lv lE lQ η fInt fBl fBu : ℝ}
    (hfInt : fInt ∈ Icc (0 : ℝ) 1) (hfBl : fBl ∈ Icc (0 : ℝ) 1) (hfBu : fBu ∈ Icc (0 : ℝ) 1) :
    trailCandidateControl (trailSwitching ι χ lv lE lQ v) E fInt fBl fBu ∈ Icc (0 : ℝ) 1 ∧
      IsMaxOn (fun f ↦ trailHamiltonian ι β κ χ φ ω α f v E Q N lx lv lE lQ η) (Icc 0 1)
        (trailCandidateControl (trailSwitching ι χ lv lE lQ v) E fInt fBl fBu) := by
  rcases lt_trichotomy (trailSwitching ι χ lv lE lQ v) 0 with hneg | hzero | hpos
  · rw [trailCandidateControl_of_neg hneg]
    exact ⟨⟨le_rfl, zero_le_one⟩, isMaxOn_trailHamiltonian_zero_of_trailSwitching_neg hneg⟩
  · refine ⟨?_, ?_⟩
    · rw [hzero, trailCandidateControl_apply, ite_eq_right (lt_irrefl 0),
        ite_eq_right (lt_irrefl 0)]
      split_ifs with hE0 hE1
      · exact hfBl
      · exact hfBu
      · exact hfInt
    · intro f _
      have hdiff := trailHamiltonian_sub_eq_trailSwitching_mul
        ι β κ χ φ ω α f
        (trailCandidateControl (trailSwitching ι χ lv lE lQ v) E fInt fBl fBu)
        v E Q N lx lv lE lQ η
      rw [hzero, zero_mul] at hdiff
      change trailHamiltonian ι β κ χ φ ω α f v E Q N lx lv lE lQ η ≤
        trailHamiltonian ι β κ χ φ ω α
          (trailCandidateControl (trailSwitching ι χ lv lE lQ v) E fInt fBl fBu)
          v E Q N lx lv lE lQ η
      rw [hzero]; linarith
  · rw [trailCandidateControl_of_pos hpos]
    exact ⟨⟨zero_le_one, le_rfl⟩, isMaxOn_trailHamiltonian_one_of_trailSwitching_pos hpos⟩

/-- First total time derivative `ψ'` of `trailSwitching` along the primal velocity equation and
adjoint costate equations, in which the control `f` cancels identically. -/
noncomputable def trailSwitchingDeriv (ι β χ ω α v E lx lv lE lQ η : ℝ) : ℝ :=
  ι ^ 2 * lv - ι * lx + χ * η * v - 2 * χ * η * E * v +
    χ * ι * lE * v + χ * lE * β * Real.sin α + ω * lE * v -
    ι * lQ * v - β * lQ * Real.sin α

/-- Definitional unfolding of `Dynamics.trailSwitchingDeriv`. -/
lemma trailSwitchingDeriv_def (ι β χ ω α v E lx lv lE lQ η : ℝ) :
    trailSwitchingDeriv ι β χ ω α v E lx lv lE lQ η =
      ι ^ 2 * lv - ι * lx + χ * η * v - 2 * χ * η * E * v +
        χ * ι * lE * v + χ * lE * β * Real.sin α + ω * lE * v -
        ι * lQ * v - β * lQ * Real.sin α := rfl

@[simp, grind =] lemma trailSwitchingDeriv_apply (ι β χ ω α v E lx lv lE lQ η : ℝ) :
    trailSwitchingDeriv ι β χ ω α v E lx lv lE lQ η =
      ι ^ 2 * lv - ι * lx + χ * η * v - 2 * χ * η * E * v +
        χ * ι * lE * v + χ * lE * β * Real.sin α + ω * lE * v -
        ι * lQ * v - β * lQ * Real.sin α := rfl

/-- Total time derivative of `s ↦ trailSwitching ι χ (lv s) (lE s) (lQ s) (v s)` along the primal
velocity ODE and the `lv, lE, lQ` adjoint ODEs, confirming that `f(t)` cancels identically from
`ψ'(t)`. -/
theorem hasDerivAt_trailSwitching
    {ι β χ ω t : ℝ} {α x f v E lx lv lE lQ η : ℝ → ℝ}
    (hv : HasDerivAt v (ι * (f t - v t) - β * Real.sin (α (x t))) t)
    (hlv : HasDerivAt lv (ι * lv t + χ * lE t * f t - lQ t * f t - lx t) t)
    (hlE : HasDerivAt lE (η t * (2 * E t - 1)) t)
    (hlQ : HasDerivAt lQ (ω * lE t) t) :
    HasDerivAt (fun s ↦ trailSwitching ι χ (lv s) (lE s) (lQ s) (v s))
      (trailSwitchingDeriv ι β χ ω (α (x t)) (v t) (E t) (lx t) (lv t) (lE t) (lQ t) (η t)) t := by
  have hd : HasDerivAt
      (fun s ↦ ι * lv s - χ * (lE s * v s) + lQ s * v s)
      (ι * (ι * lv t + χ * lE t * f t - lQ t * f t - lx t) -
        χ * (η t * (2 * E t - 1) * v t + lE t * (ι * (f t - v t) - β * Real.sin (α (x t)))) +
        (ω * lE t * v t + lQ t * (ι * (f t - v t) - β * Real.sin (α (x t))))) t :=
    ((hlv.const_mul ι).sub ((hlE.mul hv).const_mul χ)).add (hlQ.mul hv)
  convert hd using 1
  · ext s
    rw [trailSwitching_apply]; ring
  · rw [trailSwitchingDeriv_apply]
    ring

/-- Because `f` cancels identically from `trailSwitchingDeriv`, `∂(ψ')/∂f = 0`. -/
theorem hasDerivAt_trailSwitchingDeriv_f
    (ι β χ ω α f v E lx lv lE lQ η : ℝ) :
    HasDerivAt (fun _ : ℝ ↦ trailSwitchingDeriv ι β χ ω α v E lx lv lE lQ η) 0 f :=
  hasDerivAt_const f (trailSwitchingDeriv ι β χ ω α v E lx lv lE lQ η)

/-- The **boundary singular control** `f_b = (κ + φ * N - ω * Q) / (χ * v)` keeping the runner's
energy constant (`dE/dt = 0`) along a lower (`E ≡ 0`) or upper (`E ≡ 1`) energy boundary subarc. -/
noncomputable def trailBoundaryControl (κ χ φ ω N Q v : ℝ) : ℝ :=
  (κ + φ * N - ω * Q) / (χ * v)

/-- Definitional unfolding of `Dynamics.trailBoundaryControl`. -/
lemma trailBoundaryControl_def (κ χ φ ω N Q v : ℝ) :
    trailBoundaryControl κ χ φ ω N Q v = (κ + φ * N - ω * Q) / (χ * v) := rfl

@[simp, grind =] lemma trailBoundaryControl_apply (κ χ φ ω N Q v : ℝ) :
    trailBoundaryControl κ χ φ ω N Q v = (κ + φ * N - ω * Q) / (χ * v) := rfl

/-- When `χ ≠ 0` and `v ≠ 0`, the energy rate `κ - χ * f * v + φ * N - ω * Q` vanishes if and only
if `f = trailBoundaryControl κ χ φ ω N Q v`. -/
theorem energyDeriv_eq_zero_iff_eq_trailBoundaryControl
    {κ χ φ ω f N Q v : ℝ} (hχ : χ ≠ 0) (hv : v ≠ 0) :
    κ - χ * f * v + φ * N - ω * Q = 0 ↔ f = trailBoundaryControl κ χ φ ω N Q v := by
  have hχv : χ * v ≠ 0 := mul_ne_zero hχ hv
  rw [trailBoundaryControl_apply, eq_div_iff hχv]
  constructor <;> intro h <;> linear_combination -h

/-- The **boundary state-constraint penalty multiplier** `η` obtained by solving `ψ'(t) = 0` on an
energy boundary subarc where `1 - 2 * E ≠ 0` (in particular `E = 0` or `E = 1`). -/
noncomputable def trailBoundaryPenalty (ι β χ ω α v E lx lv lE lQ : ℝ) : ℝ :=
  (ι * lx + ι * lQ * v + lQ * β * Real.sin α - ι ^ 2 * lv -
    ι * χ * lE * v - ω * lE * v - χ * β * lE * Real.sin α) /
    (χ * v - 2 * E * χ * v)

/-- Definitional unfolding of `Dynamics.trailBoundaryPenalty`. -/
lemma trailBoundaryPenalty_def (ι β χ ω α v E lx lv lE lQ : ℝ) :
    trailBoundaryPenalty ι β χ ω α v E lx lv lE lQ =
      (ι * lx + ι * lQ * v + lQ * β * Real.sin α - ι ^ 2 * lv -
        ι * χ * lE * v - ω * lE * v - χ * β * lE * Real.sin α) /
        (χ * v - 2 * E * χ * v) := rfl

@[simp, grind =] lemma trailBoundaryPenalty_apply (ι β χ ω α v E lx lv lE lQ : ℝ) :
    trailBoundaryPenalty ι β χ ω α v E lx lv lE lQ =
      (ι * lx + ι * lQ * v + lQ * β * Real.sin α - ι ^ 2 * lv -
        ι * χ * lE * v - ω * lE * v - χ * β * lE * Real.sin α) /
        (χ * v - 2 * E * χ * v) := rfl

/-- Whenever `χ * v - 2 * E * χ * v ≠ 0`, `trailSwitchingDeriv = 0` holds if and only if
`η = trailBoundaryPenalty`. -/
theorem trailSwitchingDeriv_eq_zero_iff_eq_trailBoundaryPenalty
    {ι β χ ω α v E lx lv lE lQ η : ℝ} (hden : χ * v - 2 * E * χ * v ≠ 0) :
    trailSwitchingDeriv ι β χ ω α v E lx lv lE lQ η = 0 ↔
      η = trailBoundaryPenalty ι β χ ω α v E lx lv lE lQ := by
  rw [trailSwitchingDeriv_apply, trailBoundaryPenalty_apply, eq_div_iff hden]
  constructor <;> intro h <;> linear_combination h

/-- Second total time derivative `ψ''` of `trailSwitching` along the primal-dual dynamics,
including spatial terrain curvature `α'` (`d(α(x(t)))/dt = α'(x(t)) * v(t)`) and multiplier
derivative `η'`. -/
noncomputable def trailSwitchingSecondDeriv
    (ι β κ χ φ ω α α' f v E Q N lx lv lE lQ η η' : ℝ) : ℝ :=
  ι ^ 2 * (ι * lv + χ * lE * f - lQ * f - lx) -
    ι * (β * lv * Real.cos α * α') +
    χ * η' * (1 - 2 * E) * v -
    2 * χ * η * (κ - χ * f * v + φ * N - ω * Q) * v +
    χ * η * (1 - 2 * E) * (ι * (f - v) - β * Real.sin α) +
    ((χ * ι + ω) * η * (2 * E - 1) - ι * ω * lE) * v +
    ((χ * ι + ω) * lE - ι * lQ) * (ι * (f - v) - β * Real.sin α) +
    β * (χ * η * (2 * E - 1) - ω * lE) * Real.sin α +
    β * (χ * lE - lQ) * Real.cos α * α' * v

/-- Definitional unfolding of `Dynamics.trailSwitchingSecondDeriv`. -/
lemma trailSwitchingSecondDeriv_def
    (ι β κ χ φ ω α α' f v E Q N lx lv lE lQ η η' : ℝ) :
    trailSwitchingSecondDeriv ι β κ χ φ ω α α' f v E Q N lx lv lE lQ η η' =
      ι ^ 2 * (ι * lv + χ * lE * f - lQ * f - lx) -
        ι * (β * lv * Real.cos α * α') +
        χ * η' * (1 - 2 * E) * v -
        2 * χ * η * (κ - χ * f * v + φ * N - ω * Q) * v +
        χ * η * (1 - 2 * E) * (ι * (f - v) - β * Real.sin α) +
        ((χ * ι + ω) * η * (2 * E - 1) - ι * ω * lE) * v +
        ((χ * ι + ω) * lE - ι * lQ) * (ι * (f - v) - β * Real.sin α) +
        β * (χ * η * (2 * E - 1) - ω * lE) * Real.sin α +
        β * (χ * lE - lQ) * Real.cos α * α' * v := rfl

@[simp, grind =] lemma trailSwitchingSecondDeriv_apply
    (ι β κ χ φ ω α α' f v E Q N lx lv lE lQ η η' : ℝ) :
    trailSwitchingSecondDeriv ι β κ χ φ ω α α' f v E Q N lx lv lE lQ η η' =
      ι ^ 2 * (ι * lv + χ * lE * f - lQ * f - lx) -
        ι * (β * lv * Real.cos α * α') +
        χ * η' * (1 - 2 * E) * v -
        2 * χ * η * (κ - χ * f * v + φ * N - ω * Q) * v +
        χ * η * (1 - 2 * E) * (ι * (f - v) - β * Real.sin α) +
        ((χ * ι + ω) * η * (2 * E - 1) - ι * ω * lE) * v +
        ((χ * ι + ω) * lE - ι * lQ) * (ι * (f - v) - β * Real.sin α) +
        β * (χ * η * (2 * E - 1) - ω * lE) * Real.sin α +
        β * (χ * lE - lQ) * Real.cos α * α' * v := rfl

/-- Total time derivative of `trailSwitchingDeriv` along the primal (`x', v', E'`), terrain
(`α'`), adjoint (`lx', lv', lE', lQ'`), and multiplier (`η'`) derivatives at `t`. -/
theorem hasDerivAt_trailSwitchingDeriv
    {ι β κ χ φ ω t : ℝ} {α α' x f v E Q N lx lv lE lQ η η' : ℝ → ℝ}
    (hx : HasDerivAt x (v t) t)
    (hα : HasDerivAt α (α' (x t)) (x t))
    (hv : HasDerivAt v (ι * (f t - v t) - β * Real.sin (α (x t))) t)
    (hE : HasDerivAt E (κ - χ * f t * v t + φ * N t - ω * Q t) t)
    (hlx : HasDerivAt lx (β * lv t * Real.cos (α (x t)) * α' (x t)) t)
    (hlv : HasDerivAt lv (ι * lv t + χ * lE t * f t - lQ t * f t - lx t) t)
    (hlE : HasDerivAt lE (η t * (2 * E t - 1)) t)
    (hlQ : HasDerivAt lQ (ω * lE t) t)
    (hη : HasDerivAt η (η' t) t) :
    HasDerivAt
      (fun s ↦ trailSwitchingDeriv ι β χ ω (α (x s)) (v s) (E s) (lx s) (lv s) (lE s) (lQ s) (η s))
      (trailSwitchingSecondDeriv ι β κ χ φ ω (α (x t)) (α' (x t)) (f t) (v t) (E t) (Q t) (N t)
        (lx t) (lv t) (lE t) (lQ t) (η t) (η' t)) t := by
  have hsin := (Real.hasDerivAt_sin (α (x t))).comp t (hα.comp t hx)
  have h12 : HasDerivAt (fun s ↦ ι ^ 2 * lv s - ι * lx s)
      (ι ^ 2 * (ι * lv t + χ * lE t * f t - lQ t * f t - lx t) -
        ι * (β * lv t * Real.cos (α (x t)) * α' (x t))) t :=
    (hlv.const_mul (ι ^ 2)).sub (hlx.const_mul ι)
  have h3_left : HasDerivAt (fun s ↦ χ * η s * (1 - 2 * E s))
      ((χ * η' t) * (1 - 2 * E t) + (χ * η t) * (0 - 2 * (κ - χ * f t * v t + φ * N t - ω * Q t)))
      t :=
    (hη.const_mul χ).mul ((hasDerivAt_const t (1 : ℝ)).sub (hE.const_mul 2))
  have h3 := h3_left.mul hv
  have h4_left : HasDerivAt (fun s ↦ (χ * ι + ω) * lE s - ι * lQ s)
      ((χ * ι + ω) * (η t * (2 * E t - 1)) - ι * (ω * lE t)) t :=
    (hlE.const_mul (χ * ι + ω)).sub (hlQ.const_mul ι)
  have h4 := h4_left.mul hv
  have h5_left : HasDerivAt (fun s ↦ β * (χ * lE s - lQ s))
      (β * (χ * (η t * (2 * E t - 1)) - ω * lE t)) t :=
    ((hlE.const_mul χ).sub hlQ).const_mul β
  have h5 := h5_left.mul hsin
  have hsum := ((h12.add h3).add h4).add h5
  convert hsum using 1
  · ext s
    simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, trailSwitchingDeriv_apply]; ring
  · simp only [Function.comp_apply, trailSwitchingSecondDeriv_apply]
    ring

/-- The **Generalized Legendre–Clebsch (GLC) expression**
`∂(ψ'')/∂f = 2 * ι^2 * (χ * lE - lQ) + ι * ω * lE + 2 * χ^2 * v^2 * η + χ * η * (ι - 2 * ι * E)`
for singular subarcs of intrinsic order `q = 1`. -/
def trailGLC (ι χ ω v E lE lQ η : ℝ) : ℝ :=
  2 * ι ^ 2 * (χ * lE - lQ) + ι * ω * lE + 2 * χ ^ 2 * v ^ 2 * η + χ * η * (ι - 2 * ι * E)

/-- Definitional unfolding of `Dynamics.trailGLC`. -/
lemma trailGLC_def (ι χ ω v E lE lQ η : ℝ) :
    trailGLC ι χ ω v E lE lQ η =
      2 * ι ^ 2 * (χ * lE - lQ) + ι * ω * lE + 2 * χ ^ 2 * v ^ 2 * η +
        χ * η * (ι - 2 * ι * E) := rfl

@[simp, grind =] lemma trailGLC_apply (ι χ ω v E lE lQ η : ℝ) :
    trailGLC ι χ ω v E lE lQ η =
      2 * ι ^ 2 * (χ * lE - lQ) + ι * ω * lE + 2 * χ ^ 2 * v ^ 2 * η +
        χ * η * (ι - 2 * ι * E) := rfl

/-- Exact affine dependence of `trailSwitchingSecondDeriv` on `f`, with slope `trailGLC`. -/
theorem trailSwitchingSecondDeriv_sub_eq_trailGLC_mul
    (ι β κ χ φ ω α α' f f₀ v E Q N lx lv lE lQ η η' : ℝ) :
    trailSwitchingSecondDeriv ι β κ χ φ ω α α' f v E Q N lx lv lE lQ η η' -
      trailSwitchingSecondDeriv ι β κ χ φ ω α α' f₀ v E Q N lx lv lE lQ η η' =
      trailGLC ι χ ω v E lE lQ η * (f - f₀) := by
  rw [trailSwitchingSecondDeriv_apply, trailSwitchingSecondDeriv_apply, trailGLC_apply]; ring

/-- Exact partial derivative `∂(ψ'')/∂f = trailGLC ι χ ω v E lE lQ η`, establishing intrinsic
singular order `q = 1` whenever `trailGLC ≠ 0`. -/
theorem hasDerivAt_trailSwitchingSecondDeriv_f
    (ι β κ χ φ ω α α' f v E Q N lx lv lE lQ η η' : ℝ) :
    HasDerivAt
      (fun u ↦ trailSwitchingSecondDeriv ι β κ χ φ ω α α' u v E Q N lx lv lE lQ η η')
      (trailGLC ι χ ω v E lE lQ η) f := by
  have hlin : HasDerivAt
      (fun u ↦ trailSwitchingSecondDeriv ι β κ χ φ ω α α' f v E Q N lx lv lE lQ η η' +
        trailGLC ι χ ω v E lE lQ η * (u - f))
      (0 + trailGLC ι χ ω v E lE lQ η * (1 - 0)) f :=
    (hasDerivAt_const f _).add (((hasDerivAt_id f).sub (hasDerivAt_const f f)).const_mul _)
  convert hlin using 1
  · ext u
    have hdiff := trailSwitchingSecondDeriv_sub_eq_trailGLC_mul
      ι β κ χ φ ω α α' u f v E Q N lx lv lE lQ η η'
    linarith
  · ring

/-- The **interior singular control** `f_int` obtained by solving `ψ''(t) = 0` when `0 < E(t) < 1`
(`η = 0`, `η' = 0`) and `ψ(t) = 0`. -/
noncomputable def trailInteriorControl (ι β χ ω α v lx lE lQ : ℝ) : ℝ :=
  (ι ^ 2 * lx + 2 * ι * ω * lE * v + β * Real.sin α * (ι * χ * lE - ι * lQ + 2 * ω * lE)) /
    (2 * ι ^ 2 * χ * lE - 2 * ι ^ 2 * lQ + ι * ω * lE)

/-- Definitional unfolding of `Dynamics.trailInteriorControl`. -/
lemma trailInteriorControl_def (ι β χ ω α v lx lE lQ : ℝ) :
    trailInteriorControl ι β χ ω α v lx lE lQ =
      (ι ^ 2 * lx + 2 * ι * ω * lE * v + β * Real.sin α * (ι * χ * lE - ι * lQ + 2 * ω * lE)) /
        (2 * ι ^ 2 * χ * lE - 2 * ι ^ 2 * lQ + ι * ω * lE) := rfl

@[simp, grind =] lemma trailInteriorControl_apply (ι β χ ω α v lx lE lQ : ℝ) :
    trailInteriorControl ι β χ ω α v lx lE lQ =
      (ι ^ 2 * lx + 2 * ι * ω * lE * v + β * Real.sin α * (ι * χ * lE - ι * lQ + 2 * ω * lE)) /
        (2 * ι ^ 2 * χ * lE - 2 * ι ^ 2 * lQ + ι * ω * lE) := rfl

/-- Exact algebraic decomposition of `trailSwitchingSecondDeriv` at `η = 0, η' = 0`, showing that
all spatial curvature terms `α'` factor through `(ι^2 - β * cos α * α') * ψ` and therefore vanish
identically whenever `ψ = 0`. -/
theorem trailSwitchingSecondDeriv_interior_eq
    (ι β κ χ φ ω α α' f v E Q N lx lv lE lQ : ℝ) :
    trailSwitchingSecondDeriv ι β κ χ φ ω α α' f v E Q N lx lv lE lQ 0 0 =
      (2 * ι ^ 2 * χ * lE - 2 * ι ^ 2 * lQ + ι * ω * lE) * f -
        (ι ^ 2 * lx + 2 * ι * ω * lE * v +
          β * Real.sin α * (ι * χ * lE - ι * lQ + 2 * ω * lE)) +
        (ι ^ 2 - β * Real.cos α * α') * trailSwitching ι χ lv lE lQ v := by
  rw [trailSwitchingSecondDeriv_apply, trailSwitching_apply]; ring

/-- On any interior singular arc (`η = 0`, `η' = 0`, `trailSwitching = 0`) with nonzero GLC
denominator `2 * ι^2 * χ * lE - 2 * ι^2 * lQ + ι * ω * lE ≠ 0`, even on variable-curvature
terrain (`α'(x) ≠ 0`), `trailSwitchingSecondDeriv = 0` holds if and only if
`f = trailInteriorControl`. -/
theorem trailSwitchingSecondDeriv_interior_eq_zero_iff
    {ι β κ χ φ ω x f v E Q N lx lv lE lQ : ℝ} {α α' : ℝ → ℝ}
    (hψ : trailSwitching ι χ lv lE lQ v = 0)
    (hden : 2 * ι ^ 2 * χ * lE - 2 * ι ^ 2 * lQ + ι * ω * lE ≠ 0) :
    trailSwitchingSecondDeriv ι β κ χ φ ω (α x) (α' x) f v E Q N lx lv lE lQ 0 0 = 0 ↔
      f = trailInteriorControl ι β χ ω (α x) v lx lE lQ := by
  rw [trailSwitchingSecondDeriv_interior_eq, hψ, mul_zero, add_zero,
    trailInteriorControl_apply, eq_div_iff hden]
  constructor <;> intro h <;> linear_combination h

/-- Nonnegativity of `trailGLC` on an interior singular subarc (`η = 0`). -/
theorem trailGLC_nonneg_of_interior
    {ι χ ω v E lE lQ η : ℝ}
    (hη : η = 0) (hι : 0 ≤ ι) (hχ : 0 ≤ χ) (hω : 0 ≤ ω) (hlE : 0 ≤ lE) (hlQ : lQ ≤ 0) :
    0 ≤ trailGLC ι χ ω v E lE lQ η := by
  subst hη
  rw [trailGLC_apply]
  have h1 : 0 ≤ χ * lE - lQ := sub_nonneg.mpr (le_trans hlQ (mul_nonneg hχ hlE))
  have h2 : 0 ≤ 2 * ι ^ 2 * (χ * lE - lQ) :=
    mul_nonneg (mul_nonneg zero_le_two (sq_nonneg ι)) h1
  have h3 : 0 ≤ ι * ω * lE := mul_nonneg (mul_nonneg hι hω) hlE
  linarith

/-- Strict positivity of `trailGLC` on an interior singular subarc (`η = 0`) when `0 < ι`,
`0 < χ`, and `0 < lE`. -/
theorem trailGLC_pos_of_interior
    {ι χ ω v E lE lQ η : ℝ}
    (hη : η = 0) (hι : 0 < ι) (hχ : 0 < χ) (hω : 0 ≤ ω) (hlE : 0 < lE) (hlQ : lQ ≤ 0) :
    0 < trailGLC ι χ ω v E lE lQ η := by
  subst hη
  rw [trailGLC_apply]
  have h1 : 0 < χ * lE - lQ := lt_of_lt_of_le (mul_pos hχ hlE) (by linarith)
  have h2 : 0 < 2 * ι ^ 2 * (χ * lE - lQ) :=
    mul_pos (mul_pos two_pos (sq_pos_of_pos hι)) h1
  have h3 : 0 ≤ ι * ω * lE := mul_nonneg (mul_nonneg hι.le hω) hlE.le
  linarith

/-- Nonnegativity of `trailGLC` on a lower-boundary singular subarc (`E = 0` with `0 ≤ η`). -/
theorem trailGLC_nonneg_of_lowerBoundary
    {ι χ ω v E lE lQ η : ℝ}
    (hE : E = 0) (hι : 0 ≤ ι) (hχ : 0 ≤ χ) (hω : 0 ≤ ω)
    (hlE : 0 ≤ lE) (hlQ : lQ ≤ 0) (hη : 0 ≤ η) :
    0 ≤ trailGLC ι χ ω v E lE lQ η := by
  subst hE
  rw [trailGLC_apply]
  have h1 : 0 ≤ 2 * ι ^ 2 * (χ * lE - lQ) :=
    mul_nonneg (mul_nonneg zero_le_two (sq_nonneg ι))
      (sub_nonneg.mpr (le_trans hlQ (mul_nonneg hχ hlE)))
  have h2 : 0 ≤ ι * ω * lE := mul_nonneg (mul_nonneg hι hω) hlE
  have h3 : 0 ≤ 2 * χ ^ 2 * v ^ 2 * η :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg χ)) (sq_nonneg v)) hη
  have h4 : 0 ≤ χ * η * (ι - 2 * ι * 0) := by
    simpa only [mul_zero, sub_zero] using mul_nonneg (mul_nonneg hχ hη) hι
  linarith

/-- Reduced **upper-boundary (`E = 1`) Generalized Legendre–Clebsch expression** obtained after
eliminating `-χ * ι * η` via `ψ = 0` and `ψ' = 0`. -/
noncomputable def trailGLCUpperReduced (ι β χ α v lx lE lQ η : ℝ) : ℝ :=
  2 * χ ^ 2 * v ^ 2 * η + (ι ^ 2 / v) * lx - (1 / v) * ι * β * (χ * lE - lQ) * Real.sin α

/-- Definitional unfolding of `Dynamics.trailGLCUpperReduced`. -/
lemma trailGLCUpperReduced_def (ι β χ α v lx lE lQ η : ℝ) :
    trailGLCUpperReduced ι β χ α v lx lE lQ η =
      2 * χ ^ 2 * v ^ 2 * η + (ι ^ 2 / v) * lx -
        (1 / v) * ι * β * (χ * lE - lQ) * Real.sin α := rfl

@[simp, grind =] lemma trailGLCUpperReduced_apply (ι β χ α v lx lE lQ η : ℝ) :
    trailGLCUpperReduced ι β χ α v lx lE lQ η =
      2 * χ ^ 2 * v ^ 2 * η + (ι ^ 2 / v) * lx -
        (1 / v) * ι * β * (χ * lE - lQ) * Real.sin α := rfl

/-- **Upper-boundary calibration damping numerator identity.** Whenever `E = 1`, `ψ = 0`,
`ψ' = 0`, and `v ≠ 0`, the damping combination `2 * ι * (χ * lE - lQ) + ω * lE - χ * η` equals
`(ι / v) * lx - (β / v) * (χ * lE - lQ) * sin α`. -/
theorem trailUpperDampingNumerator_eq
    {ι β χ ω α v lx lv lE lQ η : ℝ}
    (hψ : trailSwitching ι χ lv lE lQ v = 0)
    (hψ' : trailSwitchingDeriv ι β χ ω α v 1 lx lv lE lQ η = 0)
    (hv : v ≠ 0) :
    2 * ι * (χ * lE - lQ) + ω * lE - χ * η =
      (ι / v) * lx - (β / v) * (χ * lE - lQ) * Real.sin α := by
  rw [trailSwitching_apply] at hψ
  rw [trailSwitchingDeriv_apply] at hψ'
  have hmul : (2 * ι * (χ * lE - lQ) + ω * lE - χ * η) * v =
      ι * lx - β * (χ * lE - lQ) * Real.sin α := by
    linear_combination hψ' - ι * hψ
  calc
    2 * ι * (χ * lE - lQ) + ω * lE - χ * η
        = ((2 * ι * (χ * lE - lQ) + ω * lE - χ * η) * v) / v := (mul_div_cancel_right₀ _ hv).symm
    _ = (ι * lx - β * (χ * lE - lQ) * Real.sin α) / v := by rw [hmul]
    _ = (ι / v) * lx - (β / v) * (χ * lE - lQ) * Real.sin α := by ring

/-- **Exact upper-boundary GLC reduction (`E = 1`).** Whenever `E = 1`, `ψ = 0`, `ψ' = 0`, and
`v ≠ 0`, `trailGLC` equals `trailGLCUpperReduced`. -/
theorem trailGLC_eq_trailGLCUpperReduced
    {ι β χ ω α v lx lv lE lQ η : ℝ}
    (hψ : trailSwitching ι χ lv lE lQ v = 0)
    (hψ' : trailSwitchingDeriv ι β χ ω α v 1 lx lv lE lQ η = 0)
    (hv : v ≠ 0) :
    trailGLC ι χ ω v 1 lE lQ η = trailGLCUpperReduced ι β χ α v lx lE lQ η := by
  have hdamp := trailUpperDampingNumerator_eq hψ hψ' hv
  rw [trailGLC_apply, trailGLCUpperReduced_apply]
  linear_combination ι * hdamp

/-- Upper-boundary GLC reduction specialized directly to `η = trailBoundaryPenalty` when `χ ≠ 0`
and `v ≠ 0`. -/
theorem trailGLC_trailBoundaryPenalty_eq_trailGLCUpperReduced
    {ι β χ ω α v lx lv lE lQ : ℝ}
    (hψ : trailSwitching ι χ lv lE lQ v = 0) (hχ : χ ≠ 0) (hv : v ≠ 0) :
    let η := trailBoundaryPenalty ι β χ ω α v 1 lx lv lE lQ
    trailGLC ι χ ω v 1 lE lQ η = trailGLCUpperReduced ι β χ α v lx lE lQ η := by
  intro η
  have hden : χ * v - 2 * 1 * χ * v ≠ 0 := by
    have hmul : χ * v ≠ 0 := mul_ne_zero hχ hv
    intro hzero
    apply hmul
    linarith
  have hψ' : trailSwitchingDeriv ι β χ ω α v 1 lx lv lE lQ η = 0 :=
    (trailSwitchingDeriv_eq_zero_iff_eq_trailBoundaryPenalty hden).mpr rfl
  exact trailGLC_eq_trailGLCUpperReduced hψ hψ' hv

/-- Strict positivity of `trailGLCUpperReduced` on flat or downhill segments (`sin α ≤ 0`). -/
theorem trailGLCUpperReduced_pos_of_sin_nonpos
    {ι β χ α v lx lE lQ η : ℝ}
    (hsin : Real.sin α ≤ 0) (hι : 0 < ι) (hβ : 0 ≤ β) (hχ : 0 ≤ χ)
    (hv : 0 < v) (hlx : 0 < lx) (hlE : 0 ≤ lE) (hlQ : lQ ≤ 0) (hη : 0 ≤ η) :
    0 < trailGLCUpperReduced ι β χ α v lx lE lQ η := by
  rw [trailGLCUpperReduced_apply]
  have h1 : 0 ≤ 2 * χ ^ 2 * v ^ 2 * η :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg χ)) (sq_nonneg v)) hη
  have h2 : 0 < (ι ^ 2 / v) * lx :=
    mul_pos (div_pos (sq_pos_of_pos hι) hv) hlx
  have hcoeff : 0 ≤ (1 / v) * ι * β * (χ * lE - lQ) :=
    mul_nonneg
      (mul_nonneg (mul_nonneg (one_div_nonneg.mpr hv.le) hι.le) hβ)
      (sub_nonneg.mpr (le_trans hlQ (mul_nonneg hχ hlE)))
  have h3 : 0 ≤ -((1 / v) * ι * β * (χ * lE - lQ) * Real.sin α) :=
    neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hcoeff hsin)
  linarith

/-- Sharp uphill inclination threshold for `0 ≤ trailGLCUpperReduced` on an upper-boundary
singular subarc (`E = 1`). -/
theorem trailGLCUpperReduced_nonneg_iff
    {ι β χ α v lx lE lQ η : ℝ}
    (hv : 0 < v) (hι : 0 < ι) (hβ : 0 < β) (hμ : 0 < χ * lE - lQ) :
    0 ≤ trailGLCUpperReduced ι β χ α v lx lE lQ η ↔
      Real.sin α ≤ (2 * χ ^ 2 * v ^ 3 * η + ι ^ 2 * lx) / (ι * β * (χ * lE - lQ)) := by
  have hden : 0 < ι * β * (χ * lE - lQ) := mul_pos (mul_pos hι hβ) hμ
  have hv_ne : v ≠ 0 := hv.ne'
  rw [trailGLCUpperReduced_apply, le_div_iff₀ hden]
  constructor <;> intro h
  · have hmul : 0 ≤ v * (2 * χ ^ 2 * v ^ 2 * η + ι ^ 2 / v * lx -
        1 / v * ι * β * (χ * lE - lQ) * Real.sin α) := mul_nonneg hv.le h
    have hexpand : v * (2 * χ ^ 2 * v ^ 2 * η + ι ^ 2 / v * lx -
        1 / v * ι * β * (χ * lE - lQ) * Real.sin α) =
        2 * χ ^ 2 * v ^ 3 * η + ι ^ 2 * lx - Real.sin α * (ι * β * (χ * lE - lQ)) := by
      field_simp [hv_ne]
    linarith
  · have hsub : 0 ≤ (2 * χ ^ 2 * v ^ 3 * η + ι ^ 2 * lx -
        Real.sin α * (ι * β * (χ * lE - lQ))) / v :=
      div_nonneg (by linarith) hv.le
    have hexpand : (2 * χ ^ 2 * v ^ 3 * η + ι ^ 2 * lx -
        Real.sin α * (ι * β * (χ * lE - lQ))) / v =
        2 * χ ^ 2 * v ^ 2 * η + ι ^ 2 / v * lx -
        1 / v * ι * β * (χ * lE - lQ) * Real.sin α := by
      field_simp [hv_ne]
    linarith

/-- Negated form of `trailGLCUpperReduced_nonneg_iff`, characterizing steep uphill breakdown of the
upper-boundary GLC condition (`trailGLCUpperReduced < 0`). -/
theorem trailGLCUpperReduced_neg_iff
    {ι β χ α v lx lE lQ η : ℝ}
    (hv : 0 < v) (hι : 0 < ι) (hβ : 0 < β) (hμ : 0 < χ * lE - lQ) :
    trailGLCUpperReduced ι β χ α v lx lE lQ η < 0 ↔
      (2 * χ ^ 2 * v ^ 3 * η + ι ^ 2 * lx) / (ι * β * (χ * lE - lQ)) < Real.sin α := by
  rw [← not_le, trailGLCUpperReduced_nonneg_iff hv hι hβ hμ, not_le]

/-! ### 5. Non-vacuity and separation witnesses on `[Nontrivial]` carriers -/

/-- Positive `[Nontrivial]` witness for `IsTrailComplementarityOn` on `[0, 1]` with an active
boundary multiplier (`E = 0`, `η = 1`). -/
theorem exists_isTrailComplementarityOn :
    ∃ E η : ℝ → ℝ, IsTrailComplementarityOn (Icc 0 1) E η ∧ η 0 ≠ 0 := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 1, ?_, one_ne_zero⟩
  intro _ _
  exact ⟨zero_le_one, by ring⟩

/-- Negative `[Nontrivial]` witness refuting `IsTrailComplementarityOn` on `[0, 1]` when an
interior energy trajectory (`E = 1 / 2`) carries a positive penalty (`η = 1`). -/
theorem exists_not_isTrailComplementarityOn :
    ∃ E η : ℝ → ℝ, ¬ IsTrailComplementarityOn (Icc 0 1) E η := by
  refine ⟨fun _ ↦ 1 / 2, fun _ ↦ 1, ?_⟩
  intro h
  have h0 := h.mul_sub_sq_eq_zero (left_mem_Icc.mpr zero_le_one)
  norm_num at h0

/-- Joint `[Nontrivial]` smooth witness satisfying both `IsTrailAdjointOn (Icc 0 1)` and
`IsTrailAdjointTerminal` on `[0, 1]`. -/
theorem exists_isTrailAdjointOn_and_terminal :
    ∃ lx lv lE lQ : ℝ → ℝ,
      IsTrailAdjointOn (Icc 0 1) 1 1 1 1 0 0 0 0 (fun _ ↦ 1 / 2) 0 lx lv lE lQ ∧
        IsTrailAdjointTerminal lx lv lE lQ := by
  refine ⟨fun _ ↦ 1, fun t ↦ 1 - Real.exp (t - 1), fun _ ↦ 0, fun _ ↦ 0, ?_, ?_⟩
  · intro t _
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [Pi.zero_apply, mul_zero] using (hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt
    · have hexp := (hasDerivAt_const t (1 : ℝ)).sub
        ((Real.hasDerivAt_exp (t - 1)).comp t ((hasDerivAt_id t).sub_const 1))
      convert hexp.hasDerivWithinAt using 1
      · ext s
        simp only [Pi.sub_apply, Function.comp_apply, id_eq]
      · simp only [Pi.zero_apply]
        ring
    · simpa only [Pi.zero_apply, zero_mul] using (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt
    · simpa only [mul_zero] using (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt
  · simp only [isTrailAdjointTerminal_iff, sub_self, Real.exp_zero, and_self]

/-- Negative `[Nontrivial]` witness refuting `IsTrailAdjointOn (Icc 0 1)`. -/
theorem exists_not_isTrailAdjointOn :
    ∃ lx lv lE lQ : ℝ → ℝ,
      ¬ IsTrailAdjointOn (Icc 0 1) 1 1 1 1 0 0 0 0 (fun _ ↦ 1 / 2) 0 lx lv lE lQ := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, ?_⟩
  intro h
  have hv := (h.lambdaV (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num)).hasDerivAt
    (Icc_mem_nhds (by norm_num) (by norm_num))
  have hv0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (1 / 2) := hasDerivAt_const (1 / 2) 0
  have heq := hv.unique hv0
  norm_num at heq

/-- Positive `[Nontrivial]` physiological witness (`0 < ι, χ, ω, v`) satisfying strict GLC
positivity `0 < trailGLC` (and hence `0 ≤ trailGLC`). -/
theorem exists_trailGLC_nonneg :
    ∃ ι χ ω v E lE lQ η : ℝ,
      0 < ι ∧ 0 < χ ∧ 0 < ω ∧ 0 < v ∧ 0 ≤ trailGLC ι χ ω v E lE lQ η := by
  refine ⟨1, 1, 1, 1, 1 / 2, 1, -1, 0, one_pos, one_pos, one_pos, one_pos, ?_⟩
  rw [trailGLC_apply]
  norm_num

/-- Negative `[Nontrivial]` physiological witness (`0 < ι, χ, ω, v`, `0 < lE`, `lQ < 0`, `0 < η`,
`E = 1`) where `trailGLC < 0`, refuting unconditional `0 ≤ trailGLC` on upper-boundary arcs. -/
theorem exists_not_trailGLC_nonneg :
    ∃ ι χ ω v E lE lQ η : ℝ,
      0 < ι ∧ 0 < χ ∧ 0 < ω ∧ 0 < v ∧ ¬ 0 ≤ trailGLC ι χ ω v E lE lQ η := by
  refine ⟨10, 1, 1, 1, 1, 1, -1, 100, by norm_num, one_pos, one_pos, one_pos, ?_⟩
  rw [trailGLC_apply]
  norm_num

end Papers.arxiv_2401_02919
