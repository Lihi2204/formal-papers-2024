module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shaoqin Zheng, Min Tang, Qiang Zhang, Tao Xiong,
"High order conservative LDG-IMEX methods for the degenerate nonlinear non-equilibrium radiation
diffusion problems", arXiv:2401.15941 (arXiv:2401.15941v1, 2024-01-29),
https://arxiv.org/abs/2401.15941v1. Original paper copyright © 2024 Shaoqin Zheng, Min Tang, Qiang
Zhang, Tao Xiong, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (CC BY 4.0 Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2401_15941.ContinuousModel
public import Papers.arxiv_2401_15941.IMEXTableaux

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Continuous IMEX Predictor-Corrector Schemes and Picard Iterations

This module formalizes under standard Lean axioms the continuous-in-space IMEX time discretizations
and Picard iterations from Sections 2.1–2.3 of Zheng, Tang, Zhang, and Xiong
(`arXiv:2401.15941v1`, 2024-01-29):

1. First-order IMEX predictor and corrector steps with linear diffusion penalization
   (`α₀ ΔE`, `β₀ ΔB`, `γ₀ ΔQ`) and their steady-state penalization cancellation.
2. Multi-stage globally stiffly accurate IMEX-RK predictor and corrector stage equations,
   explicit history shorthands `rhsE`, `rhsB`, `rhsQ`, final update equation with strictly
   lower-triangular explicit stage sums (`∑_{i=1}^{s-1}`), global stiff accuracy last-stage
   readout, and rearranged linear-system forms.
3. Continuous Picard iterations for the predictor and corrector stage systems, unconditional
   fixed-point equivalences, and concrete intended-domain non-vacuity witnesses.

## Main declarations

- `Papers.arxiv_2401_15941.IsFirstOrderIMEXPredictorStep`,
  `Papers.arxiv_2401_15941.isFirstOrderIMEXPredictorStep_steady_state`.
- `Papers.arxiv_2401_15941.IsFirstOrderIMEXCorrectorStep`,
  `Papers.arxiv_2401_15941.isFirstOrderIMEXCorrectorStep_steady_state`.
- `Papers.arxiv_2401_15941.imexPredictorRhsE`,
  `Papers.arxiv_2401_15941.imexPredictorRhsB`,
  `Papers.arxiv_2401_15941.imexCorrectorRhsQ`.
- `Papers.arxiv_2401_15941.IsIMEXPredictorStage`,
  `Papers.arxiv_2401_15941.isIMEXPredictorStage_iff_rearranged`,
  `Papers.arxiv_2401_15941.IsIMEXCorrectorStage`,
  `Papers.arxiv_2401_15941.isIMEXCorrectorStage_iff_rearranged`.
- `Papers.arxiv_2401_15941.IsIMEXCorrectorFinalStep`,
  `Papers.arxiv_2401_15941.explicit_weights_last_eq_zero_of_isDIRKExplicit_of_isStifflyAccurate`,
  `Papers.arxiv_2401_15941.isIMEXCorrectorFinalStep_iff_filter_lt_last`,
  `Papers.arxiv_2401_15941.isIMEXCorrectorFinalStep_of_isGloballyStifflyAccurate`.
- `Papers.arxiv_2401_15941.IsPredictorPicardStep`,
  `Papers.arxiv_2401_15941.isPredictorPicardStep_fixed_point_iff`,
  `Papers.arxiv_2401_15941.IsCorrectorPicardStep`,
  `Papers.arxiv_2401_15941.isCorrectorPicardStep_fixed_point_iff`.
- `Papers.arxiv_2401_15941.constEquilibrium_isTwoTempSolution`,
  `Papers.arxiv_2401_15941.constEquilibrium_isPredictorReformulation`,
  `Papers.arxiv_2401_15941.sinTempProfile_nonconservative_identity`,
  `Papers.arxiv_2401_15941.sinTempProfile_grad_term_pos`.

## Source correspondence

- `main.tex` (`arXiv:2401.15941v1`, 2024-01-29):
  - Eq. (2.2) (lines 227–236): `IsFirstOrderIMEXPredictorStep`,
    `isFirstOrderIMEXPredictorStep_steady_state`.
  - Eq. (2.5) (lines 256–264): `IsFirstOrderIMEXCorrectorStep`,
    `isFirstOrderIMEXCorrectorStep_steady_state`.
  - Eq. (2.8) (lines 318–327): `IsIMEXCorrectorFinalStep`,
    `explicit_weights_last_eq_zero_of_isDIRKExplicit_of_isStifflyAccurate`,
    `isIMEXCorrectorFinalStep_iff_filter_lt_last`,
    `isIMEXCorrectorFinalStep_of_isGloballyStifflyAccurate`.
  - Eqs. (2.9), (2.10), (2.11), and (2.13) (lines 331–396):
    `imexPredictorRhsE`, `imexPredictorRhsB`, `imexCorrectorRhsQ`,
    `IsIMEXPredictorStage`, `IsIMEXCorrectorStage`,
    `isIMEXPredictorStage_iff_rearranged`, `isIMEXCorrectorStage_iff_rearranged`.
  - Eqs. (2.12) and (2.14) (lines 380–404):
    `IsPredictorPicardStep`, `isPredictorPicardStep_fixed_point_iff`,
    `IsCorrectorPicardStep`, `isCorrectorPicardStep_fixed_point_iff`.

## Formalization Notes

- In Eq. (2.9b), Eq. (2.11b), and Eq. (2.12b), the predictor `B`-equation writes `z³ (E - B)`
  rather than `4 z³ (E - B)` as derived in Eq. (2.1b). Both `cB = 4 * z³` and `cB = z³` are
  supported via the parameter `cB` in `IsIMEXPredictorStage` and `IsPredictorPicardStep`.
-/

public section

namespace Papers.arxiv_2401_15941

open MeasureTheory (fderivDivergence)

/-! ### First-Order IMEX Predictor-Corrector Steps -/

section FirstOrderIMEX

variable {d : ℕ}

/-- First-order IMEX predictor step with linear diffusion penalization terms `α₀ ΔE` and `β₀ ΔB`:
`(E_pred - Eⁿ) / Δt - div (D_rⁿ ∇Eⁿ) + α₀ ΔEⁿ = α₀ ΔE_pred + σ_pred (B_pred - E_pred)`,
`(B_pred - Bⁿ) / Δt - ℋ(κ, Tⁿ) + β₀ ΔBⁿ = β₀ ΔB_pred + 4 z³ (E_pred - B_pred)`,
`T_pred = B_pred^{1/4}`. -/
def IsFirstOrderIMEXPredictorStep (z : EuclideanSpace ℝ (Fin d) → ℝ)
    (κ dt α₀ β₀ : ℝ)
    (En Bn Tn Epred Bpred Tpred : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  (Epred x - En x) / dt -
      fderivDivergence (fun y ↦
        fluxLimitedDiffusion (absorptionCrossSection (z y) (Tn y)) (En y) ‖gradient En y‖ •
          gradient En y) x +
      α₀ * Laplacian.laplacian En x =
    α₀ * Laplacian.laplacian Epred x +
      absorptionCrossSection (z x) (Tpred x) * (Bpred x - Epred x) ∧
  (Bpred x - Bn x) / dt - nonconservativeConductionOp κ Tn x + β₀ * Laplacian.laplacian Bn x =
    β₀ * Laplacian.laplacian Bpred x + 4 * (z x) ^ 3 * (Epred x - Bpred x) ∧
  Tpred x = (Bpred x) ^ ((1 : ℝ) / 4)

/-- Definitional unfolding of `IsFirstOrderIMEXPredictorStep`. -/
theorem isFirstOrderIMEXPredictorStep_iff (z : EuclideanSpace ℝ (Fin d) → ℝ)
    (κ dt α₀ β₀ : ℝ)
    (En Bn Tn Epred Bpred Tpred : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    IsFirstOrderIMEXPredictorStep z κ dt α₀ β₀ En Bn Tn Epred Bpred Tpred x ↔
      ((Epred x - En x) / dt -
          fderivDivergence (fun y ↦
            fluxLimitedDiffusion (absorptionCrossSection (z y) (Tn y)) (En y) ‖gradient En y‖ •
              gradient En y) x +
          α₀ * Laplacian.laplacian En x =
        α₀ * Laplacian.laplacian Epred x +
          absorptionCrossSection (z x) (Tpred x) * (Bpred x - Epred x) ∧
      (Bpred x - Bn x) / dt - nonconservativeConductionOp κ Tn x + β₀ * Laplacian.laplacian Bn x =
        β₀ * Laplacian.laplacian Bpred x + 4 * (z x) ^ 3 * (Epred x - Bpred x) ∧
      Tpred x = (Bpred x) ^ ((1 : ℝ) / 4)) :=
  Iff.rfl

/-- At a steady state (`E_pred = Eⁿ` and `B_pred = Bⁿ`), the penalization terms `α₀ ΔE` and
`β₀ ΔB` cancel identically between the explicit and implicit sides of the first-order IMEX
predictor step, recovering the steady-state predictor PDE independently of `α₀, β₀, Δt`. -/
theorem isFirstOrderIMEXPredictorStep_steady_state {z : EuclideanSpace ℝ (Fin d) → ℝ}
    {κ dt α₀ β₀ : ℝ} {En Bn Tn Tpred : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hstep : IsFirstOrderIMEXPredictorStep z κ dt α₀ β₀ En Bn Tn En Bn Tpred x) :
    -fderivDivergence (fun y ↦
        fluxLimitedDiffusion (absorptionCrossSection (z y) (Tn y)) (En y) ‖gradient En y‖ •
          gradient En y) x =
      absorptionCrossSection (z x) (Tpred x) * (Bn x - En x) ∧
    -nonconservativeConductionOp κ Tn x = 4 * (z x) ^ 3 * (En x - Bn x) := by
  rw [isFirstOrderIMEXPredictorStep_iff] at hstep
  rcases hstep with ⟨hE, hB, _⟩
  rw [sub_self, zero_div, zero_sub] at hE hB
  exact ⟨by linarith, by linarith⟩

/-- First-order IMEX corrector step with linear diffusion penalization terms `α₀ ΔE` and `γ₀ ΔQ`:
`(E^{n+1} - Eⁿ) / Δt - div (D_rⁿ ∇Eⁿ) + α₀ ΔEⁿ =
  α₀ ΔE^{n+1} + σ_pred ((T^{n+1})⁴ - E^{n+1})`,
`(Q^{n+1} - Qⁿ) / Δt - div (D_rⁿ ∇Eⁿ) - div (D_tⁿ ∇Tⁿ) + γ₀ ΔQⁿ = γ₀ ΔQ^{n+1}`,
`T^{n+1} = Q^{n+1} - E^{n+1}`. -/
def IsFirstOrderIMEXCorrectorStep (z : EuclideanSpace ℝ (Fin d) → ℝ)
    (κ dt α₀ γ₀ : ℝ)
    (En Qn Tn Tpred En1 Qn1 Tn1 : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  (En1 x - En x) / dt -
      fderivDivergence (fun y ↦
        fluxLimitedDiffusion (absorptionCrossSection (z y) (Tn y)) (En y) ‖gradient En y‖ •
          gradient En y) x +
      α₀ * Laplacian.laplacian En x =
    α₀ * Laplacian.laplacian En1 x +
      absorptionCrossSection (z x) (Tpred x) * ((Tn1 x) ^ 4 - En1 x) ∧
  (Qn1 x - Qn x) / dt -
      fderivDivergence (fun y ↦
        fluxLimitedDiffusion (absorptionCrossSection (z y) (Tn y)) (En y) ‖gradient En y‖ •
          gradient En y) x -
      fderivDivergence (fun y ↦ materialConduction κ (Tn y) • gradient Tn y) x +
      γ₀ * Laplacian.laplacian Qn x =
    γ₀ * Laplacian.laplacian Qn1 x ∧
  Tn1 x = Qn1 x - En1 x

/-- Definitional unfolding of `IsFirstOrderIMEXCorrectorStep`. -/
theorem isFirstOrderIMEXCorrectorStep_iff (z : EuclideanSpace ℝ (Fin d) → ℝ)
    (κ dt α₀ γ₀ : ℝ)
    (En Qn Tn Tpred En1 Qn1 Tn1 : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    IsFirstOrderIMEXCorrectorStep z κ dt α₀ γ₀ En Qn Tn Tpred En1 Qn1 Tn1 x ↔
      ((En1 x - En x) / dt -
          fderivDivergence (fun y ↦
            fluxLimitedDiffusion (absorptionCrossSection (z y) (Tn y)) (En y) ‖gradient En y‖ •
              gradient En y) x +
          α₀ * Laplacian.laplacian En x =
        α₀ * Laplacian.laplacian En1 x +
          absorptionCrossSection (z x) (Tpred x) * ((Tn1 x) ^ 4 - En1 x) ∧
      (Qn1 x - Qn x) / dt -
          fderivDivergence (fun y ↦
            fluxLimitedDiffusion (absorptionCrossSection (z y) (Tn y)) (En y) ‖gradient En y‖ •
              gradient En y) x -
          fderivDivergence (fun y ↦ materialConduction κ (Tn y) • gradient Tn y) x +
          γ₀ * Laplacian.laplacian Qn x =
        γ₀ * Laplacian.laplacian Qn1 x ∧
      Tn1 x = Qn1 x - En1 x) :=
  Iff.rfl

/-- At a steady state (`E^{n+1} = Eⁿ` and `Q^{n+1} = Qⁿ`), the penalization terms `α₀ ΔE` and
`γ₀ ΔQ` cancel identically between the explicit and implicit sides of the first-order IMEX
corrector step, recovering the steady-state conservative equations independently of
`α₀, γ₀, Δt`. -/
theorem isFirstOrderIMEXCorrectorStep_steady_state {z : EuclideanSpace ℝ (Fin d) → ℝ}
    {κ dt α₀ γ₀ : ℝ} {En Qn Tn Tpred Tn1 : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hstep : IsFirstOrderIMEXCorrectorStep z κ dt α₀ γ₀ En Qn Tn Tpred En Qn Tn1 x) :
    -fderivDivergence (fun y ↦
        fluxLimitedDiffusion (absorptionCrossSection (z y) (Tn y)) (En y) ‖gradient En y‖ •
          gradient En y) x =
      absorptionCrossSection (z x) (Tpred x) * ((Tn1 x) ^ 4 - En x) ∧
    fderivDivergence (fun y ↦
        fluxLimitedDiffusion (absorptionCrossSection (z y) (Tn y)) (En y) ‖gradient En y‖ •
          gradient En y) x +
      fderivDivergence (fun y ↦ materialConduction κ (Tn y) • gradient Tn y) x = 0 := by
  rw [isFirstOrderIMEXCorrectorStep_iff] at hstep
  rcases hstep with ⟨hE, hQ, _⟩
  rw [sub_self, zero_div, zero_sub] at hE hQ
  exact ⟨by linarith, by linarith⟩

end FirstOrderIMEX

/-! ### High-Order Multi-Stage Continuous IMEX Equations and Picard Iterations -/

section MultiStageIMEX

variable {d s : ℕ}

/-- Explicit stage-history right-hand side `RHS_E^{(i)}` for the radiation energy equation in
the continuous multi-stage IMEX-RK predictor and corrector steps. -/
noncomputable def imexPredictorRhsE (tab : IMEXButcherTableau s)
    (z : EuclideanSpace ℝ (Fin d) → ℝ) (α₀ : ℝ)
    (E B T : Fin s → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin s) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j ∈ Finset.univ.filter (· < i),
    (tab.explicit.matrix i j *
        (fderivDivergence (fun y ↦
            fluxLimitedDiffusion (absorptionCrossSection (z y) (T j y)) (E j y)
              ‖gradient (E j) y‖ • gradient (E j) y) x -
          α₀ * Laplacian.laplacian (E j) x) +
      tab.implicit.matrix i j *
        (α₀ * Laplacian.laplacian (E j) x +
          absorptionCrossSection (z x) (T j x) * (B j x - E j x)))

/-- Definitional unfolding of `imexPredictorRhsE`. -/
theorem imexPredictorRhsE_def (tab : IMEXButcherTableau s)
    (z : EuclideanSpace ℝ (Fin d) → ℝ) (α₀ : ℝ)
    (E B T : Fin s → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin s) (x : EuclideanSpace ℝ (Fin d)) :
    imexPredictorRhsE tab z α₀ E B T i x =
      ∑ j ∈ Finset.univ.filter (· < i),
        (tab.explicit.matrix i j *
            (fderivDivergence (fun y ↦
                fluxLimitedDiffusion (absorptionCrossSection (z y) (T j y)) (E j y)
                  ‖gradient (E j) y‖ • gradient (E j) y) x -
              α₀ * Laplacian.laplacian (E j) x) +
          tab.implicit.matrix i j *
            (α₀ * Laplacian.laplacian (E j) x +
              absorptionCrossSection (z x) (T j x) * (B j x - E j x))) := by
  rfl

/-- Explicit stage-history right-hand side `RHS_B^{(i)}` for the predictor `B = T⁴` equation in
the continuous multi-stage IMEX-RK scheme (parameterized by `cB`, taking `cB = 4 * z(x)³` for the
exact multiplied equation or the unscaled coupling `cB = z(x)³`). -/
noncomputable def imexPredictorRhsB (tab : IMEXButcherTableau s)
    (κ β₀ cB : ℝ) (E B T : Fin s → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin s) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j ∈ Finset.univ.filter (· < i),
    (tab.explicit.matrix i j *
        (nonconservativeConductionOp κ (T j) x - β₀ * Laplacian.laplacian (B j) x) +
      tab.implicit.matrix i j *
        (β₀ * Laplacian.laplacian (B j) x + cB * (E j x - B j x)))

/-- Definitional unfolding of `imexPredictorRhsB`. -/
theorem imexPredictorRhsB_def (tab : IMEXButcherTableau s)
    (κ β₀ cB : ℝ) (E B T : Fin s → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin s) (x : EuclideanSpace ℝ (Fin d)) :
    imexPredictorRhsB tab κ β₀ cB E B T i x =
      ∑ j ∈ Finset.univ.filter (· < i),
        (tab.explicit.matrix i j *
            (nonconservativeConductionOp κ (T j) x - β₀ * Laplacian.laplacian (B j) x) +
          tab.implicit.matrix i j *
            (β₀ * Laplacian.laplacian (B j) x + cB * (E j x - B j x))) := by
  rfl

/-- Explicit stage-history right-hand side `RHS_Q^{(i)}` for the conservative total-energy `Q`
equation in the continuous multi-stage IMEX-RK corrector step. -/
noncomputable def imexCorrectorRhsQ (tab : IMEXButcherTableau s)
    (z : EuclideanSpace ℝ (Fin d) → ℝ) (κ γ₀ : ℝ)
    (E Q T : Fin s → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin s) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j ∈ Finset.univ.filter (· < i),
    (tab.explicit.matrix i j *
        (fderivDivergence (fun y ↦
            fluxLimitedDiffusion (absorptionCrossSection (z y) (T j y)) (E j y)
              ‖gradient (E j) y‖ • gradient (E j) y) x +
          fderivDivergence (fun y ↦ materialConduction κ (T j y) • gradient (T j) y) x -
          γ₀ * Laplacian.laplacian (Q j) x) +
      tab.implicit.matrix i j * (γ₀ * Laplacian.laplacian (Q j) x))

/-- Definitional unfolding of `imexCorrectorRhsQ`. -/
theorem imexCorrectorRhsQ_def (tab : IMEXButcherTableau s)
    (z : EuclideanSpace ℝ (Fin d) → ℝ) (κ γ₀ : ℝ)
    (E Q T : Fin s → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin s) (x : EuclideanSpace ℝ (Fin d)) :
    imexCorrectorRhsQ tab z κ γ₀ E Q T i x =
      ∑ j ∈ Finset.univ.filter (· < i),
        (tab.explicit.matrix i j *
            (fderivDivergence (fun y ↦
                fluxLimitedDiffusion (absorptionCrossSection (z y) (T j y)) (E j y)
                  ‖gradient (E j) y‖ • gradient (E j) y) x +
              fderivDivergence (fun y ↦ materialConduction κ (T j y) • gradient (T j) y) x -
              γ₀ * Laplacian.laplacian (Q j) x) +
          tab.implicit.matrix i j * (γ₀ * Laplacian.laplacian (Q j) x)) := by
  rfl

/-- Continuous multi-stage IMEX predictor stage equation with implicit diagonal coefficient `a_ii`,
linear diffusion weights `α₀, β₀`, and explicit stage histories `rhsE`, `rhsB`. -/
def IsIMEXPredictorStage (dt aii α₀ β₀ σVal cB rhsE rhsB : ℝ)
    (En Bn EStage BStage : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  (EStage x - En x) / dt =
    rhsE + aii * (α₀ * Laplacian.laplacian EStage x + σVal * (BStage x - EStage x)) ∧
  (BStage x - Bn x) / dt =
    rhsB + aii * (β₀ * Laplacian.laplacian BStage x + cB * (EStage x - BStage x))

/-- Definitional unfolding of `IsIMEXPredictorStage`. -/
theorem isIMEXPredictorStage_iff (dt aii α₀ β₀ σVal cB rhsE rhsB : ℝ)
    (En Bn EStage BStage : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    IsIMEXPredictorStage dt aii α₀ β₀ σVal cB rhsE rhsB En Bn EStage BStage x ↔
      ((EStage x - En x) / dt =
        rhsE + aii * (α₀ * Laplacian.laplacian EStage x + σVal * (BStage x - EStage x)) ∧
      (BStage x - Bn x) / dt =
        rhsB + aii * (β₀ * Laplacian.laplacian BStage x + cB * (EStage x - BStage x))) :=
  Iff.rfl

/-- Algebraic rearrangement of the continuous IMEX predictor stage into the linear-system form
used for the Picard iteration:
`(1 / Δt + a_ii σ) E_stage - a_ii α₀ ΔE_stage - a_ii σ B_stage = rhsE + (1 / Δt) Eⁿ`,
`(1 / Δt + a_ii cB) B_stage - a_ii β₀ ΔB_stage - a_ii cB E_stage = rhsB + (1 / Δt) Bⁿ`. -/
theorem isIMEXPredictorStage_iff_rearranged {dt aii α₀ β₀ σVal cB rhsE rhsB : ℝ}
    {En Bn EStage BStage : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    IsIMEXPredictorStage dt aii α₀ β₀ σVal cB rhsE rhsB En Bn EStage BStage x ↔
      ((1 / dt + aii * σVal) * EStage x - aii * α₀ * Laplacian.laplacian EStage x -
          aii * σVal * BStage x = rhsE + (1 / dt) * En x ∧
        (1 / dt + aii * cB) * BStage x - aii * β₀ * Laplacian.laplacian BStage x -
          aii * cB * EStage x = rhsB + (1 / dt) * Bn x) := by
  rw [isIMEXPredictorStage_iff]
  have hdiv : ∀ u v : ℝ, (u - v) / dt = (1 / dt) * u - (1 / dt) * v := fun u v ↦ by ring
  rw [hdiv, hdiv]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- Continuous multi-stage IMEX corrector stage equation with implicit diagonal coefficient `a_ii`,
linear diffusion weights `α₀, γ₀`, and explicit stage histories `rhsE`, `rhsQ`. -/
def IsIMEXCorrectorStage (dt aii α₀ γ₀ σVal rhsE rhsQ : ℝ)
    (En Qn EStage QStage TStage : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  (EStage x - En x) / dt =
    rhsE + aii * (α₀ * Laplacian.laplacian EStage x + σVal * ((TStage x) ^ 4 - EStage x)) ∧
  (QStage x - Qn x) / dt = rhsQ + aii * γ₀ * Laplacian.laplacian QStage x ∧
  TStage x = QStage x - EStage x

/-- Definitional unfolding of `IsIMEXCorrectorStage`. -/
theorem isIMEXCorrectorStage_iff (dt aii α₀ γ₀ σVal rhsE rhsQ : ℝ)
    (En Qn EStage QStage TStage : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    IsIMEXCorrectorStage dt aii α₀ γ₀ σVal rhsE rhsQ En Qn EStage QStage TStage x ↔
      ((EStage x - En x) / dt =
        rhsE + aii * (α₀ * Laplacian.laplacian EStage x + σVal * ((TStage x) ^ 4 - EStage x)) ∧
      (QStage x - Qn x) / dt = rhsQ + aii * γ₀ * Laplacian.laplacian QStage x ∧
      TStage x = QStage x - EStage x) :=
  Iff.rfl

/-- Algebraic rearrangement of the continuous IMEX corrector stage into the decoupled linear `Q`
equation and Picard `E` equation. -/
theorem isIMEXCorrectorStage_iff_rearranged {dt aii α₀ γ₀ σVal rhsE rhsQ : ℝ}
    {En Qn EStage QStage TStage : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    IsIMEXCorrectorStage dt aii α₀ γ₀ σVal rhsE rhsQ En Qn EStage QStage TStage x ↔
      ((1 / dt + aii * σVal) * EStage x - aii * α₀ * Laplacian.laplacian EStage x -
          aii * σVal * (TStage x) ^ 4 = rhsE + (1 / dt) * En x ∧
        (1 / dt) * QStage x - aii * γ₀ * Laplacian.laplacian QStage x = rhsQ + (1 / dt) * Qn x ∧
        TStage x = QStage x - EStage x) := by
  rw [isIMEXCorrectorStage_iff]
  have hdiv : ∀ u v : ℝ, (u - v) / dt = (1 / dt) * u - (1 / dt) * v := fun u v ↦ by ring
  rw [hdiv, hdiv]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, h3⟩

/-- Continuous final multi-stage IMEX corrector update `(E^{n+1}, Q^{n+1}, T^{n+1})` from stage
values `(E^{(i)}, Q^{(i)}, T^{(i)})` with `B^{(i)} = (T^{(i)})^4`. -/
def IsIMEXCorrectorFinalStep (tab : IMEXButcherTableau s)
    (z : EuclideanSpace ℝ (Fin d) → ℝ) (κ dt α₀ γ₀ : ℝ)
    (En Qn En1 Qn1 Tn1 : EuclideanSpace ℝ (Fin d) → ℝ)
    (E Q T : Fin s → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  (En1 x - En x) / dt =
    (∑ i : Fin s, tab.explicit.weights i *
      (fderivDivergence (fun y ↦
          fluxLimitedDiffusion (absorptionCrossSection (z y) (T i y)) (E i y)
            ‖gradient (E i) y‖ • gradient (E i) y) x -
        α₀ * Laplacian.laplacian (E i) x)) +
    (∑ i : Fin s, tab.implicit.weights i *
      (α₀ * Laplacian.laplacian (E i) x +
        absorptionCrossSection (z x) (T i x) * ((T i x) ^ 4 - E i x))) ∧
  (Qn1 x - Qn x) / dt =
    (∑ i : Fin s, tab.explicit.weights i *
      (fderivDivergence (fun y ↦
          fluxLimitedDiffusion (absorptionCrossSection (z y) (T i y)) (E i y)
            ‖gradient (E i) y‖ • gradient (E i) y) x +
        fderivDivergence (fun y ↦ materialConduction κ (T i y) • gradient (T i) y) x -
        γ₀ * Laplacian.laplacian (Q i) x)) +
    γ₀ * ∑ i : Fin s, tab.implicit.weights i * Laplacian.laplacian (Q i) x ∧
  Tn1 x = Qn1 x - En1 x

/-- Definitional unfolding of `IsIMEXCorrectorFinalStep`. -/
theorem isIMEXCorrectorFinalStep_iff (tab : IMEXButcherTableau s)
    (z : EuclideanSpace ℝ (Fin d) → ℝ) (κ dt α₀ γ₀ : ℝ)
    (En Qn En1 Qn1 Tn1 : EuclideanSpace ℝ (Fin d) → ℝ)
    (E Q T : Fin s → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    IsIMEXCorrectorFinalStep tab z κ dt α₀ γ₀ En Qn En1 Qn1 Tn1 E Q T x ↔
      ((En1 x - En x) / dt =
        (∑ i : Fin s, tab.explicit.weights i *
          (fderivDivergence (fun y ↦
              fluxLimitedDiffusion (absorptionCrossSection (z y) (T i y)) (E i y)
                ‖gradient (E i) y‖ • gradient (E i) y) x -
            α₀ * Laplacian.laplacian (E i) x)) +
        (∑ i : Fin s, tab.implicit.weights i *
          (α₀ * Laplacian.laplacian (E i) x +
            absorptionCrossSection (z x) (T i x) * ((T i x) ^ 4 - E i x))) ∧
      (Qn1 x - Qn x) / dt =
        (∑ i : Fin s, tab.explicit.weights i *
          (fderivDivergence (fun y ↦
              fluxLimitedDiffusion (absorptionCrossSection (z y) (T i y)) (E i y)
                ‖gradient (E i) y‖ • gradient (E i) y) x +
            fderivDivergence (fun y ↦ materialConduction κ (T i y) • gradient (T i) y) x -
            γ₀ * Laplacian.laplacian (Q i) x)) +
        γ₀ * ∑ i : Fin s, tab.implicit.weights i * Laplacian.laplacian (Q i) x ∧
      Tn1 x = Qn1 x - En1 x) :=
  Iff.rfl

/-- For any DIRK–explicit, stiffly accurate `(m + 1)`-stage IMEX Butcher tableau, the final
explicit quadrature weight vanishes (`b̂_{m+1} = 0`), since `b̂_{m+1} = â_{m+1, m+1}` by stiff
accuracy and `â_{m+1, m+1} = 0` by strict lower triangularity of the explicit matrix. -/
theorem explicit_weights_last_eq_zero_of_isDIRKExplicit_of_isStifflyAccurate
    {m : ℕ} {tab : IMEXButcherTableau (m + 1)}
    (hDIRK : tab.IsDIRKExplicit) (hSA : tab.IsStifflyAccurate) :
    tab.explicit.weights (Fin.last m) = 0 := by
  have hExp := (IMEXButcherTableau.isDIRKExplicit_iff.mp hDIRK).2
  have hSAe := (IMEXButcherTableau.isStifflyAccurate_iff.mp hSA).2
  rw [← ButcherTableau.isStifflyAccurate_iff.mp hSAe (Fin.last m)]
  exact ButcherTableau.isExplicit_iff.mp hExp (Fin.last m) (Fin.last m) le_rfl

private lemma sum_explicit_weights_eq_filter_lt_last {m : ℕ} {tab : IMEXButcherTableau (m + 1)}
    (hb : tab.explicit.weights (Fin.last m) = 0) (g : Fin (m + 1) → ℝ) :
    (∑ i : Fin (m + 1), tab.explicit.weights i * g i) =
      ∑ i ∈ Finset.univ.filter (· < Fin.last m), tab.explicit.weights i * g i := by
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
  have hlt : ¬ i < Fin.last m := fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have heq : i = Fin.last m := le_antisymm (Fin.le_last i) (le_of_not_gt hlt)
  rw [heq, hb, zero_mul]

private lemma sum_filter_lt_last_add_last {m : ℕ} (g : Fin (m + 1) → ℝ) :
    (∑ j ∈ Finset.univ.filter (· < Fin.last m), g j) + g (Fin.last m) =
      ∑ j : Fin (m + 1), g j := by
  have hnotmem : Fin.last m ∉ Finset.univ.filter (· < Fin.last m) := by simp
  have hins : insert (Fin.last m) (Finset.univ.filter (· < Fin.last m)) = Finset.univ := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact (lt_or_eq_of_le (Fin.le_last j)).symm
  calc
    (∑ j ∈ Finset.univ.filter (· < Fin.last m), g j) + g (Fin.last m) =
        g (Fin.last m) + ∑ j ∈ Finset.univ.filter (· < Fin.last m), g j := add_comm _ _
    _ = ∑ j ∈ insert (Fin.last m) (Finset.univ.filter (· < Fin.last m)), g j :=
        (Finset.sum_insert hnotmem).symm
    _ = ∑ j : Fin (m + 1), g j := by rw [hins]

/-- When the final explicit weight vanishes (`b̂_{m+1} = 0`, as holds for every DIRK–explicit
stiffly accurate tableau), `IsIMEXCorrectorFinalStep` is equivalent to summing the explicit stage
terms over `i < Fin.last m` (`1 ≤ i ≤ s - 1`) and the implicit stage terms over all stages
`Fin (m + 1)` (`1 ≤ i ≤ s`). -/
theorem isIMEXCorrectorFinalStep_iff_filter_lt_last {m : ℕ} {tab : IMEXButcherTableau (m + 1)}
    {z : EuclideanSpace ℝ (Fin d) → ℝ} {κ dt α₀ γ₀ : ℝ}
    {En Qn En1 Qn1 Tn1 : EuclideanSpace ℝ (Fin d) → ℝ}
    {E Q T : Fin (m + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hb : tab.explicit.weights (Fin.last m) = 0) :
    IsIMEXCorrectorFinalStep tab z κ dt α₀ γ₀ En Qn En1 Qn1 Tn1 E Q T x ↔
      ((En1 x - En x) / dt =
        (∑ i ∈ Finset.univ.filter (· < Fin.last m), tab.explicit.weights i *
          (fderivDivergence (fun y ↦
              fluxLimitedDiffusion (absorptionCrossSection (z y) (T i y)) (E i y)
                ‖gradient (E i) y‖ • gradient (E i) y) x -
            α₀ * Laplacian.laplacian (E i) x)) +
        (∑ i : Fin (m + 1), tab.implicit.weights i *
          (α₀ * Laplacian.laplacian (E i) x +
            absorptionCrossSection (z x) (T i x) * ((T i x) ^ 4 - E i x))) ∧
      (Qn1 x - Qn x) / dt =
        (∑ i ∈ Finset.univ.filter (· < Fin.last m), tab.explicit.weights i *
          (fderivDivergence (fun y ↦
              fluxLimitedDiffusion (absorptionCrossSection (z y) (T i y)) (E i y)
                ‖gradient (E i) y‖ • gradient (E i) y) x +
            fderivDivergence (fun y ↦ materialConduction κ (T i y) • gradient (T i) y) x -
            γ₀ * Laplacian.laplacian (Q i) x)) +
        γ₀ * ∑ i : Fin (m + 1), tab.implicit.weights i * Laplacian.laplacian (Q i) x ∧
      Tn1 x = Qn1 x - En1 x) := by
  rw [isIMEXCorrectorFinalStep_iff, sum_explicit_weights_eq_filter_lt_last hb,
    sum_explicit_weights_eq_filter_lt_last hb]

/-- For any DIRK–explicit, globally stiffly accurate `(m + 1)`-stage IMEX Butcher tableau, if the
final stage `Fin.last m` satisfies the continuous IMEX corrector stage equation with consistent
stage cross-section `σ(z(x), T_{m+1}(x))` and stage histories `imexPredictorRhsE` (with
`B_j = T_j⁴`) and `imexCorrectorRhsQ`, then the final stage `(E_{m+1}, Q_{m+1}, T_{m+1})`
satisfies the cumulative final update `IsIMEXCorrectorFinalStep` without an extra quadrature
evaluation. -/
theorem isIMEXCorrectorFinalStep_of_isGloballyStifflyAccurate
    {m : ℕ} {tab : IMEXButcherTableau (m + 1)}
    {z : EuclideanSpace ℝ (Fin d) → ℝ} {κ dt α₀ γ₀ : ℝ}
    {En Qn : EuclideanSpace ℝ (Fin d) → ℝ}
    {E Q T : Fin (m + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hDIRK : tab.IsDIRKExplicit)
    (hGSA : IsGloballyStifflyAccurate tab)
    (hstage : IsIMEXCorrectorStage dt (tab.implicit.matrix (Fin.last m) (Fin.last m)) α₀ γ₀
      (absorptionCrossSection (z x) (T (Fin.last m) x))
      (imexPredictorRhsE tab z α₀ E (fun j y ↦ (T j y) ^ 4) T (Fin.last m) x)
      (imexCorrectorRhsQ tab z κ γ₀ E Q T (Fin.last m) x)
      En Qn (E (Fin.last m)) (Q (Fin.last m)) (T (Fin.last m)) x) :
    IsIMEXCorrectorFinalStep tab z κ dt α₀ γ₀ En Qn
      (E (Fin.last m)) (Q (Fin.last m)) (T (Fin.last m)) E Q T x := by
  have hSA := (isGloballyStifflyAccurate_iff.mp hGSA).1
  have hSAi :=
    ButcherTableau.isStifflyAccurate_iff.mp (IMEXButcherTableau.isStifflyAccurate_iff.mp hSA).1
  have hSAe :=
    ButcherTableau.isStifflyAccurate_iff.mp (IMEXButcherTableau.isStifflyAccurate_iff.mp hSA).2
  have hb := explicit_weights_last_eq_zero_of_isDIRKExplicit_of_isStifflyAccurate hDIRK hSA
  rw [isIMEXCorrectorFinalStep_iff_filter_lt_last hb]
  rw [isIMEXCorrectorStage_iff, imexPredictorRhsE_def, imexCorrectorRhsQ_def] at hstage
  rcases hstage with ⟨hE, hQ, hT⟩
  refine ⟨?_, ?_, hT⟩
  · rw [Finset.sum_add_distrib, add_assoc] at hE
    simp only [hSAe, hSAi] at hE
    rwa [sum_filter_lt_last_add_last (fun j : Fin (m + 1) ↦
      tab.implicit.weights j *
        (α₀ * Laplacian.laplacian (E j) x +
          absorptionCrossSection (z x) (T j x) * ((T j x) ^ 4 - E j x)))] at hE
  · rw [Finset.sum_add_distrib, add_assoc, mul_assoc] at hQ
    simp only [hSAe, hSAi] at hQ
    rw [sum_filter_lt_last_add_last (fun j : Fin (m + 1) ↦
      tab.implicit.weights j * (γ₀ * Laplacian.laplacian (Q j) x))] at hQ
    have hfac :
        (∑ j : Fin (m + 1), tab.implicit.weights j * (γ₀ * Laplacian.laplacian (Q j) x)) =
          γ₀ * ∑ j : Fin (m + 1), tab.implicit.weights j * Laplacian.laplacian (Q j) x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rwa [hfac] at hQ

/-- Continuous Picard iteration step updating `(E^{i,l+1}, B^{i,l+1})` from the frozen
cross-section `σ(z(x), (B^{i,l}(x))^{1/4})` evaluated at iterate `l`. -/
def IsPredictorPicardStep (z : EuclideanSpace ℝ (Fin d) → ℝ)
    (dt aii α₀ β₀ cB rhsE rhsB : ℝ)
    (En Bn Bl Enext Bnext : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  let σl := absorptionCrossSection (z x) ((Bl x) ^ ((1 : ℝ) / 4))
  (1 / dt + aii * σl) * Enext x - aii * α₀ * Laplacian.laplacian Enext x -
      aii * σl * Bnext x = rhsE + (1 / dt) * En x ∧
  (1 / dt + aii * cB) * Bnext x - aii * β₀ * Laplacian.laplacian Bnext x -
      aii * cB * Enext x = rhsB + (1 / dt) * Bn x

/-- Definitional unfolding of `IsPredictorPicardStep`. -/
theorem isPredictorPicardStep_iff (z : EuclideanSpace ℝ (Fin d) → ℝ)
    (dt aii α₀ β₀ cB rhsE rhsB : ℝ)
    (En Bn Bl Enext Bnext : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    IsPredictorPicardStep z dt aii α₀ β₀ cB rhsE rhsB En Bn Bl Enext Bnext x ↔
      ((1 / dt + aii * absorptionCrossSection (z x) ((Bl x) ^ ((1 : ℝ) / 4))) * Enext x -
          aii * α₀ * Laplacian.laplacian Enext x -
          aii * absorptionCrossSection (z x) ((Bl x) ^ ((1 : ℝ) / 4)) * Bnext x =
        rhsE + (1 / dt) * En x ∧
      (1 / dt + aii * cB) * Bnext x - aii * β₀ * Laplacian.laplacian Bnext x -
          aii * cB * Enext x = rhsB + (1 / dt) * Bn x) :=
  Iff.rfl

/-- Fixed-point equivalence for the continuous predictor Picard iteration: `(E, B)` is a fixed
point of `IsPredictorPicardStep` if and only if `(E, B)` solves the nonlinear continuous IMEX
predictor stage equation `IsIMEXPredictorStage` with `T = B^{1/4}`. -/
theorem isPredictorPicardStep_fixed_point_iff {z : EuclideanSpace ℝ (Fin d) → ℝ}
    {dt aii α₀ β₀ cB rhsE rhsB : ℝ}
    {En Bn E B : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    IsPredictorPicardStep z dt aii α₀ β₀ cB rhsE rhsB En Bn B E B x ↔
      IsIMEXPredictorStage dt aii α₀ β₀
        (absorptionCrossSection (z x) ((B x) ^ ((1 : ℝ) / 4))) cB rhsE rhsB En Bn E B x := by
  rw [isPredictorPicardStep_iff, isIMEXPredictorStage_iff_rearranged]

/-- Continuous Picard iteration step for the corrector step: given `Q_stage` and predictor
cross-section `σ_pred`, update `E^{i,l+1}` linearly from `B^{i,l}` and set
`B^{i,l+1} = (Q_stage - E^{i,l+1})⁴`. -/
def IsCorrectorPicardStep (dt aii α₀ σPred rhsE : ℝ)
    (En QStage Bl Enext Bnext : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  (1 / dt + aii * σPred) * Enext x - aii * α₀ * Laplacian.laplacian Enext x =
    aii * σPred * Bl x + rhsE + (1 / dt) * En x ∧
  Bnext x = (QStage x - Enext x) ^ 4

/-- Definitional unfolding of `IsCorrectorPicardStep`. -/
theorem isCorrectorPicardStep_iff (dt aii α₀ σPred rhsE : ℝ)
    (En QStage Bl Enext Bnext : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    IsCorrectorPicardStep dt aii α₀ σPred rhsE En QStage Bl Enext Bnext x ↔
      ((1 / dt + aii * σPred) * Enext x - aii * α₀ * Laplacian.laplacian Enext x =
        aii * σPred * Bl x + rhsE + (1 / dt) * En x ∧
      Bnext x = (QStage x - Enext x) ^ 4) :=
  Iff.rfl

/-- Fixed-point equivalence for the continuous corrector Picard iteration: `(E, (Q - E)⁴)` is a
fixed point of `IsCorrectorPicardStep` together with the linear `Q` equation if and only if
`(E, Q, Q - E)` solves `IsIMEXCorrectorStage`. -/
theorem isCorrectorPicardStep_fixed_point_iff {dt aii α₀ γ₀ σPred rhsE rhsQ : ℝ}
    {En Qn E Q : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hQ : (1 / dt) * Q x - aii * γ₀ * Laplacian.laplacian Q x = rhsQ + (1 / dt) * Qn x) :
    IsCorrectorPicardStep dt aii α₀ σPred rhsE En Q (fun y ↦ (Q y - E y) ^ 4)
        E (fun y ↦ (Q y - E y) ^ 4) x ↔
      IsIMEXCorrectorStage dt aii α₀ γ₀ σPred rhsE rhsQ En Qn E Q (fun y ↦ Q y - E y) x := by
  rw [isCorrectorPicardStep_iff, isIMEXCorrectorStage_iff_rearranged]
  constructor
  · rintro ⟨h1, _⟩
    exact ⟨by linarith, hQ, rfl⟩
  · rintro ⟨h1, _, _⟩
    exact ⟨by linarith, rfl⟩

end MultiStageIMEX

/-! ### Concrete Intended-Domain Non-Vacuity Witnesses -/

section Witnesses

/-- A spatially and temporally constant positive thermal equilibrium state `T(t, x) = c > 0`,
`E(t, x) = c⁴` with positive atomic number `z(x) > 0` and conductivity `κ ≥ 0` is a classical
pointwise solution of the 2T radiation diffusion system on `EuclideanSpace ℝ (Fin 1)`. -/
theorem constEquilibrium_isTwoTempSolution {z : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hz : ∀ y, 0 < z y) {κ : ℝ} (hκ : 0 ≤ κ) {c : ℝ} (hc : 0 < c)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    IsTwoTempSolution z κ (fun _ _ ↦ c ^ 4) (fun _ _ ↦ c) t x ∧
      0 < absorptionCrossSection (z x) c ∧
      0 ≤ materialConduction κ c := by
  refine ⟨(isTwoTempSolution_iff z κ _ _ t x).mpr ⟨?_, ?_⟩,
    absorptionCrossSection_pos (hz x) hc, materialConduction_nonneg hκ hc.le⟩
  · have hflux : (fun y : EuclideanSpace ℝ (Fin 1) ↦
        radiationDiffusionCoeff z (fun _ _ ↦ c ^ 4) (fun _ _ ↦ c) t y •
          gradient (fun _ ↦ c ^ 4) y) = fun _ ↦ 0 := by
      ext y i
      simp [gradient_fun_const]
    rw [hflux, fderivDivergence_zero, deriv_const, sub_self, sub_self, mul_zero]
  · have hflux : (fun y : EuclideanSpace ℝ (Fin 1) ↦
        materialConduction κ c • gradient (fun _ ↦ c) y) = fun _ ↦ 0 := by
      ext y i
      simp [gradient_fun_const]
    rw [hflux, fderivDivergence_zero, deriv_const, sub_self, sub_self, mul_zero]

/-- The constant positive equilibrium state `T(t, x) = c > 0`, `E(t, x) = c⁴` satisfies every
hypothesis and conclusion of `isPredictorReformulation_of_isTwoTempSolution`. -/
theorem constEquilibrium_isPredictorReformulation {z : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hz : ∀ y, 0 < z y) {κ : ℝ} (hκ : 0 ≤ κ) {c : ℝ} (hc : 0 < c)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    IsPredictorReformulation z κ (fun _ _ ↦ c ^ 4) (fun _ _ ↦ c ^ 4) (fun _ _ ↦ c) t x :=
  isPredictorReformulation_of_isTwoTempSolution
    (constEquilibrium_isTwoTempSolution hz hκ hc t x).1
    (differentiableAt_const c) contDiffAt_const hc

/-- Concrete non-constant positive `C²` temperature profile `T(x) = 2 + sin(x₀)` on
`EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def sinTempProfile (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  2 + Real.sin (x 0)

/-- Definitional unfolding of `sinTempProfile`. -/
theorem sinTempProfile_def (x : EuclideanSpace ℝ (Fin 1)) :
    sinTempProfile x = 2 + Real.sin (x 0) := by rfl

/-- `sinTempProfile` is strictly positive everywhere (`≥ 1 > 0`). -/
theorem sinTempProfile_pos (x : EuclideanSpace ℝ (Fin 1)) : 0 < sinTempProfile x := by
  rw [sinTempProfile_def]
  linarith [Real.neg_one_le_sin (x 0)]

/-- `sinTempProfile` is `C²` at every point of `EuclideanSpace ℝ (Fin 1)`. -/
theorem sinTempProfile_contDiffAt (x : EuclideanSpace ℝ (Fin 1)) :
    ContDiffAt ℝ 2 sinTempProfile x := by
  have hproj : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.contDiffAt
  exact contDiffAt_const.add hproj.sin

/-- The coordinate partial derivative of `sinTempProfile` is `cos(x₀)`. -/
theorem gradient_sinTempProfile (x : EuclideanSpace ℝ (Fin 1)) :
    gradient sinTempProfile x 0 = Real.cos (x 0) := by
  have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
  have hsin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (y 0))
      (Real.cos (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x :=
    hproj.sin
  have hadd : HasFDerivAt sinTempProfile
      (0 + Real.cos (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x :=
    (hasFDerivAt_const (2 : ℝ) x).add hsin
  have hinner := inner_gradient_left (𝕜 := ℝ) (f := sinTempProfile) (x := x)
    (y := EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  rw [EuclideanSpace.inner_single_right, hadd.fderiv] at hinner
  simpa [EuclideanSpace.single] using hinner

/-- Non-constant witness for `four_mul_cube_mul_div_materialConduction_eq` on `sinTempProfile`. -/
theorem sinTempProfile_nonconservative_identity (κ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    4 * (sinTempProfile x) ^ 3 *
        fderivDivergence
          (fun y ↦ materialConduction κ (sinTempProfile y) • gradient sinTempProfile y) x =
      nonconservativeConductionOp κ sinTempProfile x :=
  four_mul_cube_mul_div_materialConduction_eq
    (sinTempProfile_contDiffAt x) (sinTempProfile_pos x)

/-- At `x = 0`, the non-conservative gradient correction `3 T(0)^{9/2} ‖∇T(0)‖²` for
`sinTempProfile` is strictly positive (specifically `3 · 2^{9/2} > 0`), showing that the
non-conservative term in `four_mul_cube_mul_div_materialConduction_eq` does not vanish
vacuously. -/
theorem sinTempProfile_grad_term_pos :
    0 < 3 * sinTempProfile 0 ^ ((9 : ℝ) / 2) * ‖gradient sinTempProfile 0‖ ^ 2 := by
  have hnorm : ‖gradient sinTempProfile 0‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, gradient_sinTempProfile]
    simp
  rw [hnorm, mul_one]
  exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (sinTempProfile_pos 0) _)

end Witnesses

end Papers.arxiv_2401_15941
