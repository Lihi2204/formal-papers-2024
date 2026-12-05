module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meghdad Saeedian, Chengyi Tu, Fabio
   Menegazzo, Paolo D'Odorico, Sandro Azaele, Samir Suweis, "Modelling co-evolution of resource
   feedback and social network dynamics in human-environmental systems", arXiv:2403.10938 (v1),
   https://arxiv.org/abs/2403.10938v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_10938.RateEquations
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Analytical Steady States for Quenched Binary State (`QBS`) Dynamics

Formalizes the stationary negative-link balance, the 8-equation stationary system reduction, the
exact closed-form solution for the zero-positive-link closure (`ρ_b = ρ_d = ρ_e = 0`) together
with the `R' = 1 / 2` boundary branch, coupling to stationary resource dynamics, large-degree
plateau asymptotics, and concrete rational active coupled steady-state witnesses under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2403_10938.qbsNegBalance`, `qbs_cooperatorDeriv_eq_zero_iff`: stationary balance
  between negative link densities.
* `Papers.arxiv_2403_10938.qbsStationarySystem`, `qbsRateRHS_eq_zero_iff_stationarySystem`:
  equivalence of `∀ i, qbsRateRHS μ R' ρ i = 0` with the 8-equation stationary system.
* `Papers.arxiv_2403_10938.qbsAnalyticG0`, `qbsAnalyticG1`, `qbsAnalyticG2`, `qbsAnalyticX`,
  `qbsAnalyticRho`: closed-form algebraic coefficients and pair-density profile.
* `Papers.arxiv_2403_10938.qbsRateRHS_noPosLinks_eq_zero_iff`,
  `qbsRateRHS_noPosLinks_half_eq_zero_iff`, `qbsRateRHS_qbsAnalyticX_eq_zero`: complete
  characterization of zero-positive-link equilibria and forward validity of `qbsAnalyticX`.
* `Papers.arxiv_2403_10938.qbsCoupledSteady`, `qbsAnalyticX_tendsto_atTop`: coupled steady-state
  equation and `μ → ∞` plateau limit.
* `Papers.arxiv_2403_10938.qbs_active_coupled_witness_one`,
  `qbs_active_coupled_witness_two`, `qbs_line866_literal_nonzero`: concrete rational active
  steady-state witnesses and source discrepancy witness for `Draft.tex` line 866.

## Source correspondence

Formalizes `Draft.tex` (`arXiv:2403.10938v1`): Section 3.2,
Figure 9(A), and Appendix D.1 (`\label{Appendix_Analytic_QBS}`, lines
831--899).

## Formalization notes

* `Draft.tex` line 866 (6th equation of `\label{RE_set_inv_q}`) prints `(\rho_c - \rho_e / 2)`
  in place of `(\rho_c - \rho_f / 2)` from `d\rho_f/dt = 0` in `\label{RE_quenched}`
  (line 810); `qbsStationarySystem` uses `\rho .c - \rho .f / 2`, and
  `qbs_line866_literal_nonzero` records a source discrepancy witness showing that the literal
  `\rho .e / 2` formula evaluates to `9 / 40 ≠ 0` at the active stationary state
  `(R' = 1 / 4, μ = 5)`.
* `Draft.tex` line 885 writes unprimed `R` in `1 - 4 R + ...` for `R'`.
* `Draft.tex` line 877 mentions substituting `\rho_e = 0`, while the closed-form solution uses
  the full no-positive-link closure `\rho_b = \rho_d = \rho_e = 0` stated on line 875.
-/

namespace Papers.arxiv_2403_10938

noncomputable section

public section

/-! ### 1. Stationary Balance and 8-Equation Reduction (`ce_ae_q`, `RE_set_inv_q`) -/

/-- Stationary negative-link balance `(1 - R') * (ρ_c + ρ_e) = R' * (ρ_a + ρ_e)`. -/
def qbsNegBalance (R' : ℝ) (ρ : PairType → ℝ) : Prop :=
  (1 - R') * (ρ .c + ρ .e) = R' * (ρ .a + ρ .e)

/-- Definitional unfolding of `qbsNegBalance`. -/
theorem qbsNegBalance_def (R' : ℝ) (ρ : PairType → ℝ) :
    qbsNegBalance R' ρ ↔ (1 - R') * (ρ .c + ρ .e) = R' * (ρ .a + ρ .e) := by rfl

/-- Ratio form `ρ_c + ρ_e = (R' / (1 - R')) * (ρ_a + ρ_e)` when `1 - R' ≠ 0`. -/
theorem qbsNegBalance_iff_div {R' : ℝ} (hR1 : 1 - R' ≠ 0) (ρ : PairType → ℝ) :
    qbsNegBalance R' ρ ↔ ρ .c + ρ .e = (R' / (1 - R')) * (ρ .a + ρ .e) := by
  rw [qbsNegBalance_def, div_mul_eq_mul_div, eq_div_iff hR1, mul_comm (ρ .c + ρ .e)]

/-- Equivalence between zero cooperator-density derivative and `qbsNegBalance`. -/
theorem qbs_cooperatorDeriv_eq_zero_iff {μ R' : ℝ} {ρ : PairType → ℝ} (hμ : μ ≠ 0)
    (hx : cooperatorDensity ρ ≠ 0) (hφ : defectorDensity ρ ≠ 0) :
    qbsRateRHS μ R' ρ .a + qbsRateRHS μ R' ρ .b +
        (qbsRateRHS μ R' ρ .e + qbsRateRHS μ R' ρ .f) / 2 = 0 ↔
      qbsNegBalance R' ρ := by
  rw [qbs_cooperatorDensity_deriv μ R' hx hφ, mul_eq_zero, or_iff_right hμ, qbsNegBalance_def]
  constructor <;> intro h <;> linarith

/-- The 8-equation stationary `QBS` system, using the corrected term
`ρ_c - ρ_f / 2` in the 6th equation. -/
def qbsStationarySystem (μ R' : ℝ) (ρ : PairType → ℝ) : Prop :=
  let x := cooperatorDensity ρ;
  let φ := defectorDensity ρ;
  (-R' * ρ .a + (μ - 1) * R' * (ρ .a + ρ .e) * (-(ρ .a / x) + ρ .f / (2 * φ)) = 0 ∧
  (1 - R') * ρ .e + (μ - 1) * R' * (ρ .a + ρ .e) * (-(ρ .b / x) + ρ .e / (2 * φ)) = 0 ∧
  -(1 - R') * ρ .c + (μ - 1) * R' * (ρ .a + ρ .e) * (ρ .f / (2 * x) - ρ .c / φ) = 0 ∧
  R' * ρ .e + (μ - 1) * R' * (ρ .a + ρ .e) * (ρ .e / (2 * x) - ρ .d / φ) = 0 ∧
  -ρ .e + (μ - 1) * R' * (ρ .a + ρ .e) *
    ((1 / x) * (ρ .b - ρ .e / 2) + (1 / φ) * (ρ .d - ρ .e / 2)) = 0 ∧
  R' * ρ .a + (1 - R') * ρ .c + (μ - 1) * R' * (ρ .a + ρ .e) *
    ((1 / x) * (ρ .a - ρ .f / 2) + (1 / φ) * (ρ .c - ρ .f / 2)) = 0 ∧
  μ * (-(R' / 2) * (ρ .a + ρ .e) + ((1 - R') / 2) * (ρ .c + ρ .e)) = 0 ∧
  -1 + ρ .a + ρ .b + ρ .c + ρ .d + ρ .e + ρ .f = 0)

/-- Definitional unfolding of `qbsStationarySystem`. -/
theorem qbsStationarySystem_def (μ R' : ℝ) (ρ : PairType → ℝ) :
    qbsStationarySystem μ R' ρ ↔
      let x := cooperatorDensity ρ;
      let φ := defectorDensity ρ;
      (-R' * ρ .a + (μ - 1) * R' * (ρ .a + ρ .e) * (-(ρ .a / x) + ρ .f / (2 * φ)) = 0 ∧
      (1 - R') * ρ .e + (μ - 1) * R' * (ρ .a + ρ .e) * (-(ρ .b / x) + ρ .e / (2 * φ)) = 0 ∧
      -(1 - R') * ρ .c + (μ - 1) * R' * (ρ .a + ρ .e) * (ρ .f / (2 * x) - ρ .c / φ) = 0 ∧
      R' * ρ .e + (μ - 1) * R' * (ρ .a + ρ .e) * (ρ .e / (2 * x) - ρ .d / φ) = 0 ∧
      -ρ .e + (μ - 1) * R' * (ρ .a + ρ .e) *
        ((1 / x) * (ρ .b - ρ .e / 2) + (1 / φ) * (ρ .d - ρ .e / 2)) = 0 ∧
      R' * ρ .a + (1 - R') * ρ .c + (μ - 1) * R' * (ρ .a + ρ .e) *
        ((1 / x) * (ρ .a - ρ .f / 2) + (1 / φ) * (ρ .c - ρ .f / 2)) = 0 ∧
      μ * (-(R' / 2) * (ρ .a + ρ .e) + ((1 - R') / 2) * (ρ .c + ρ .e)) = 0 ∧
      -1 + ρ .a + ρ .b + ρ .c + ρ .d + ρ .e + ρ .f = 0) := by rfl

private theorem qbsRateRHS_eq_stationary_components {μ R' : ℝ} {ρ : PairType → ℝ}
    (hbal : qbsNegBalance R' ρ) :
    let x := cooperatorDensity ρ;
    let φ := defectorDensity ρ;
    (qbsRateRHS μ R' ρ .a =
      -R' * ρ .a + (μ - 1) * R' * (ρ .a + ρ .e) * (-(ρ .a / x) + ρ .f / (2 * φ)) ∧
    qbsRateRHS μ R' ρ .b =
      (1 - R') * ρ .e + (μ - 1) * R' * (ρ .a + ρ .e) * (-(ρ .b / x) + ρ .e / (2 * φ)) ∧
    qbsRateRHS μ R' ρ .c =
      -(1 - R') * ρ .c + (μ - 1) * R' * (ρ .a + ρ .e) * (ρ .f / (2 * x) - ρ .c / φ) ∧
    qbsRateRHS μ R' ρ .d =
      R' * ρ .e + (μ - 1) * R' * (ρ .a + ρ .e) * (ρ .e / (2 * x) - ρ .d / φ) ∧
    qbsRateRHS μ R' ρ .e =
      -ρ .e + (μ - 1) * R' * (ρ .a + ρ .e) *
        ((1 / x) * (ρ .b - ρ .e / 2) + (1 / φ) * (ρ .d - ρ .e / 2)) ∧
    qbsRateRHS μ R' ρ .f =
      R' * ρ .a + (1 - R') * ρ .c + (μ - 1) * R' * (ρ .a + ρ .e) *
        ((1 / x) * (ρ .a - ρ .f / 2) + (1 / φ) * (ρ .c - ρ .f / 2))) := by
  have hneg : (1 - R') * (ρ .c + ρ .e) = R' * (ρ .a + ρ .e) := (qbsNegBalance_def R' ρ).mp hbal
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [qbsRateRHS_a, div_mul_eq_mul_div, div_mul_eq_mul_div, hneg]; ring
  · rw [qbsRateRHS_b, div_mul_eq_mul_div, div_mul_eq_mul_div, hneg]; ring
  · rw [qbsRateRHS_c, show (1 - R') / defectorDensity ρ * (ρ .c + ρ .e) =
      ((1 - R') * (ρ .c + ρ .e)) / defectorDensity ρ by ring, hneg]; ring
  · rw [qbsRateRHS_d, show (1 - R') / defectorDensity ρ * (ρ .c + ρ .e) =
      ((1 - R') * (ρ .c + ρ .e)) / defectorDensity ρ by ring, hneg]; ring
  · rw [qbsRateRHS_e, show (1 - R') / defectorDensity ρ * (ρ .c + ρ .e) =
      ((1 - R') * (ρ .c + ρ .e)) / defectorDensity ρ by ring, hneg]; ring
  · rw [qbsRateRHS_f, show (1 - R') / defectorDensity ρ * (ρ .c + ρ .e) =
      ((1 - R') * (ρ .c + ρ .e)) / defectorDensity ρ by ring, hneg]; ring

/-- Equivalence between stationary points of `qbsRateRHS` on the density hyperplane and
`qbsStationarySystem`. -/
theorem qbsRateRHS_eq_zero_iff_stationarySystem {μ R' : ℝ} {ρ : PairType → ℝ}
    (hsum : ∑ i : PairType, ρ i = 1) (hμ : μ ≠ 0)
    (hx : cooperatorDensity ρ ≠ 0) (hφ : defectorDensity ρ ≠ 0) :
    (∀ i : PairType, qbsRateRHS μ R' ρ i = 0) ↔ qbsStationarySystem μ R' ρ := by
  constructor
  · intro h
    have hbal : qbsNegBalance R' ρ :=
      (qbs_cooperatorDeriv_eq_zero_iff hμ hx hφ).mp (by rw [h .a, h .b, h .e, h .f]; norm_num)
    obtain ⟨ha, hb, hc, hd, he, hf⟩ := qbsRateRHS_eq_stationary_components (μ := μ) hbal
    have h7 : μ * (-(R' / 2) * (ρ .a + ρ .e) + ((1 - R') / 2) * (ρ .c + ρ .e)) = 0 := by
      rw [← qbs_cooperatorDensity_deriv μ R' hx hφ, h .a, h .b, h .e, h .f]; norm_num
    have h8 : -1 + ρ .a + ρ .b + ρ .c + ρ .d + ρ .e + ρ .f = 0 := by
      rw [sum_pairType] at hsum; linarith
    rw [qbsStationarySystem_def]
    exact ⟨ha ▸ h .a, hb ▸ h .b, hc ▸ h .c, hd ▸ h .d, he ▸ h .e, hf ▸ h .f, h7, h8⟩
  · intro hs
    rw [qbsStationarySystem_def] at hs
    rcases hs with ⟨h1, h2, h3, h4, h5, h6, h7, -⟩
    have hbal : qbsNegBalance R' ρ := by
      rw [mul_eq_zero, or_iff_right hμ] at h7
      rw [qbsNegBalance_def]; linarith
    obtain ⟨ha, hb, hc, hd, he, hf⟩ := qbsRateRHS_eq_stationary_components (μ := μ) hbal
    intro i; cases i
    · exact ha.trans h1
    · exact hb.trans h2
    · exact hc.trans h3
    · exact hd.trans h4
    · exact he.trans h5
    · exact hf.trans h6

/-! ### 2. Exact Closed-Form `QBS` Solution -/

/-- Coefficient `g₀(R', μ)` in the closed-form `QBS` cooperator density. -/
def qbsAnalyticG0 (R' μ : ℝ) : ℝ :=
  let q := μ - 1;
  -1 - 2 * q + 2 * R' + 2 * q * R'

/-- Definitional unfolding of `qbsAnalyticG0`. -/
theorem qbsAnalyticG0_def (R' μ : ℝ) :
    qbsAnalyticG0 R' μ = -1 - 2 * (μ - 1) + 2 * R' + 2 * (μ - 1) * R' := by rfl

/-- Simplified affine form `qbsAnalyticG0 R' μ = 1 + 2 * (R' - 1) * μ`. -/
theorem qbsAnalyticG0_eq (R' μ : ℝ) : qbsAnalyticG0 R' μ = 1 + 2 * (R' - 1) * μ := by
  rw [qbsAnalyticG0_def]; ring

/-- Discriminant `g₁(R', μ)` in the closed-form `QBS` cooperator density. -/
def qbsAnalyticG1 (R' μ : ℝ) : ℝ :=
  let q := μ - 1;
  1 - 4 * R' + 4 * q ^ 2 * R' + 4 * R' ^ 2 - 4 * q ^ 2 * R' ^ 2

/-- Definitional unfolding of `qbsAnalyticG1`. -/
theorem qbsAnalyticG1_def (R' μ : ℝ) :
    qbsAnalyticG1 R' μ =
      1 - 4 * R' + 4 * (μ - 1) ^ 2 * R' + 4 * R' ^ 2 - 4 * (μ - 1) ^ 2 * R' ^ 2 := by rfl

/-- Sum-of-squares factorization `(1 - 2 * R')^2 + 4 * (μ - 1)^2 * R' * (1 - R')` of
`qbsAnalyticG1 R' μ`. -/
theorem qbsAnalyticG1_eq (R' μ : ℝ) :
    qbsAnalyticG1 R' μ = (1 - 2 * R') ^ 2 + 4 * (μ - 1) ^ 2 * R' * (1 - R') := by
  rw [qbsAnalyticG1_def]; ring

/-- Nonnegativity of `qbsAnalyticG1 R' μ` for all `R' ∈ [0, 1]` and `μ : ℝ`. -/
theorem qbsAnalyticG1_nonneg_of_Icc {R' : ℝ} (hR0 : 0 ≤ R') (hR1 : R' ≤ 1) (μ : ℝ) :
    0 ≤ qbsAnalyticG1 R' μ := by
  rw [qbsAnalyticG1_eq]
  have h1R : 0 ≤ 1 - R' := sub_nonneg.mpr hR1
  positivity

/-- Denominator `g₂(R', μ)` in the closed-form `QBS` cooperator density. -/
def qbsAnalyticG2 (R' μ : ℝ) : ℝ :=
  let q := μ - 1;
  2 * (-1 - q + 2 * R' + 2 * q * R')

/-- Definitional unfolding of `qbsAnalyticG2`. -/
theorem qbsAnalyticG2_def (R' μ : ℝ) :
    qbsAnalyticG2 R' μ = 2 * (-1 - (μ - 1) + 2 * R' + 2 * (μ - 1) * R') := by rfl

/-- Factored form `qbsAnalyticG2 R' μ = 2 * μ * (2 * R' - 1)`. -/
theorem qbsAnalyticG2_eq (R' μ : ℝ) : qbsAnalyticG2 R' μ = 2 * μ * (2 * R' - 1) := by
  rw [qbsAnalyticG2_def]; ring

/-- Exact closed-form `QBS` cooperator density `x(R', μ)`. -/
def qbsAnalyticX (R' μ : ℝ) : ℝ :=
  (qbsAnalyticG0 R' μ + Real.sqrt (qbsAnalyticG1 R' μ)) / qbsAnalyticG2 R' μ

/-- Definitional unfolding of `qbsAnalyticX`. -/
theorem qbsAnalyticX_def (R' μ : ℝ) :
    qbsAnalyticX R' μ =
      (qbsAnalyticG0 R' μ + Real.sqrt (qbsAnalyticG1 R' μ)) / qbsAnalyticG2 R' μ := by rfl

/-- Zero-positive-link stationary pair-density profile `ρ(R', x)` with `ρ_b = ρ_d = ρ_e = 0`. -/
def qbsAnalyticRho (R' x : ℝ) : PairType → ℝ
  | .a => (R' - 1) * (2 * x - 1) / (2 * R' - 1)
  | .b => 0
  | .c => -R' * (2 * x - 1) / (2 * R' - 1)
  | .d => 0
  | .e => 0
  | .f => 1 - (R' - 1) * (2 * x - 1) / (2 * R' - 1) + R' * (2 * x - 1) / (2 * R' - 1)

@[simp]
theorem qbsAnalyticRho_a (R' x : ℝ) :
    qbsAnalyticRho R' x .a = (R' - 1) * (2 * x - 1) / (2 * R' - 1) := by rfl

@[simp]
theorem qbsAnalyticRho_b (R' x : ℝ) : qbsAnalyticRho R' x .b = 0 := by rfl

@[simp]
theorem qbsAnalyticRho_c (R' x : ℝ) :
    qbsAnalyticRho R' x .c = -R' * (2 * x - 1) / (2 * R' - 1) := by rfl

@[simp]
theorem qbsAnalyticRho_d (R' x : ℝ) : qbsAnalyticRho R' x .d = 0 := by rfl

@[simp]
theorem qbsAnalyticRho_e (R' x : ℝ) : qbsAnalyticRho R' x .e = 0 := by rfl

@[simp]
theorem qbsAnalyticRho_f (R' x : ℝ) :
    qbsAnalyticRho R' x .f =
      1 - (R' - 1) * (2 * x - 1) / (2 * R' - 1) + R' * (2 * x - 1) / (2 * R' - 1) := by rfl

/-- Simplified expression `1 + (2 * x - 1) / (2 * R' - 1)` for `qbsAnalyticRho R' x .f`. -/
theorem qbsAnalyticRho_f_eq (R' x : ℝ) :
    qbsAnalyticRho R' x .f = 1 + (2 * x - 1) / (2 * R' - 1) := by
  rw [qbsAnalyticRho_f]; ring

/-- The components of `qbsAnalyticRho R' x` always sum to `1`. -/
theorem qbsAnalyticRho_sum (R' x : ℝ) : ∑ i : PairType, qbsAnalyticRho R' x i = 1 := by
  simp only [sum_pairType, qbsAnalyticRho_a, qbsAnalyticRho_b, qbsAnalyticRho_c,
    qbsAnalyticRho_d, qbsAnalyticRho_e, qbsAnalyticRho_f]
  ring

/-- Cooperator density of `qbsAnalyticRho R' x` equals `x` when `2 * R' - 1 ≠ 0`. -/
theorem cooperatorDensity_qbsAnalyticRho {R' : ℝ} (hR2 : 2 * R' - 1 ≠ 0) (x : ℝ) :
    cooperatorDensity (qbsAnalyticRho R' x) = x := by
  rw [cooperatorDensity_def, qbsAnalyticRho_a, qbsAnalyticRho_b,
    qbsAnalyticRho_e, qbsAnalyticRho_f_eq]
  calc (R' - 1) * (2 * x - 1) / (2 * R' - 1) + 0 +
        (0 + (1 + (2 * x - 1) / (2 * R' - 1))) / 2
      = ((2 * x - 1) / 2) * ((2 * R' - 1) / (2 * R' - 1)) + 1 / 2 := by ring
    _ = x := by rw [div_self hR2]; ring

/-- Defector density of `qbsAnalyticRho R' x` equals `1 - x` when `2 * R' - 1 ≠ 0`. -/
theorem defectorDensity_qbsAnalyticRho {R' : ℝ} (hR2 : 2 * R' - 1 ≠ 0) (x : ℝ) :
    defectorDensity (qbsAnalyticRho R' x) = 1 - x := by
  have h := cooperatorDensity_add_defectorDensity (qbsAnalyticRho R' x)
  rw [qbsAnalyticRho_sum, cooperatorDensity_qbsAnalyticRho hR2] at h
  linarith

/-- `qbsAnalyticRho R' x` satisfies `qbsNegBalance R'` unconditionally. -/
theorem qbsNegBalance_qbsAnalyticRho (R' x : ℝ) : qbsNegBalance R' (qbsAnalyticRho R' x) := by
  rw [qbsNegBalance_def, qbsAnalyticRho_a, qbsAnalyticRho_c, qbsAnalyticRho_e]
  ring

private def qbsQuadPoly (R' μ x : ℝ) : ℝ :=
  μ * (2 * R' - 1) * x ^ 2 - qbsAnalyticG0 R' μ * x + (μ - 1) * (R' - 1)

private theorem qbsAnalytic_sq_sub_g1 (R' μ x : ℝ) :
    (qbsAnalyticG2 R' μ * x - qbsAnalyticG0 R' μ) ^ 2 - qbsAnalyticG1 R' μ =
      4 * μ * (2 * R' - 1) * qbsQuadPoly R' μ x := by
  simp only [qbsAnalyticG2_def, qbsAnalyticG0_def, qbsAnalyticG1_def, qbsQuadPoly]
  ring

private theorem qbsRateRHS_qbsAnalyticRho_eq {μ R' x : ℝ} (hx0 : x ≠ 0) (hx1 : 1 - x ≠ 0)
    (hR2 : 2 * R' - 1 ≠ 0) (i : PairType) :
    qbsRateRHS μ R' (qbsAnalyticRho R' x) i =
      match i with
      | .a | .c =>
        R' * (R' - 1) * (2 * x - 1) * qbsQuadPoly R' μ x /
          (x * (1 - x) * (2 * R' - 1) ^ 2)
      | .f =>
        -2 * (R' * (R' - 1) * (2 * x - 1) * qbsQuadPoly R' μ x /
          (x * (1 - x) * (2 * R' - 1) ^ 2))
      | .b | .d | .e => 0 := by
  have hcx : cooperatorDensity (qbsAnalyticRho R' x) = x := cooperatorDensity_qbsAnalyticRho hR2 x
  have hcφ : defectorDensity (qbsAnalyticRho R' x) = 1 - x := defectorDensity_qbsAnalyticRho hR2 x
  obtain ⟨d, hd_eq⟩ : ∃ d : ℝ, d = 2 * R' - 1 := ⟨_, rfl⟩
  have hd : d ≠ 0 := hd_eq.symm ▸ hR2
  cases i
  · simp only [qbsRateRHS_a, hcx, hcφ, qbsAnalyticRho_a, qbsAnalyticRho_c, qbsAnalyticRho_e,
      qbsAnalyticRho_f, qbsQuadPoly, qbsAnalyticG0_def]
    rw [← hd_eq]; field_simp [hx0, hx1, hd]; rw [hd_eq]; ring
  · simp [qbsRateRHS_b]
  · simp only [qbsRateRHS_c, hcx, hcφ, qbsAnalyticRho_a, qbsAnalyticRho_c, qbsAnalyticRho_e,
      qbsAnalyticRho_f, qbsQuadPoly, qbsAnalyticG0_def]
    rw [← hd_eq]; field_simp [hx0, hx1, hd]; rw [hd_eq]; ring
  · simp [qbsRateRHS_d]
  · simp [qbsRateRHS_e]
  · simp only [qbsRateRHS_f, hcx, hcφ, qbsAnalyticRho_a, qbsAnalyticRho_c, qbsAnalyticRho_e,
      qbsAnalyticRho_f, qbsQuadPoly, qbsAnalyticG0_def]
    rw [← hd_eq]; field_simp [hx0, hx1, hd]; rw [hd_eq]; ring

/-- Bidirectional characterization of stationary `QBS` states with no positive links
(`ρ_b = ρ_d = ρ_e = 0`) away from `R' ∈ {0, 1, 1 / 2}`. -/
theorem qbsRateRHS_noPosLinks_eq_zero_iff {μ R' : ℝ} {ρ : PairType → ℝ}
    (hb : ρ .b = 0) (hd : ρ .d = 0) (he : ρ .e = 0)
    (hsum : ∑ i : PairType, ρ i = 1)
    (hx0 : cooperatorDensity ρ ≠ 0) (hx1 : cooperatorDensity ρ ≠ 1)
    (hR0 : R' ≠ 0) (hR1 : R' ≠ 1) (hR2 : 2 * R' - 1 ≠ 0) (hμ : μ ≠ 0) :
    (∀ i : PairType, qbsRateRHS μ R' ρ i = 0) ↔
      (ρ .a = 0 ∧ ρ .c = 0 ∧ ρ .f = 1) ∨
        (ρ = qbsAnalyticRho R' (cooperatorDensity ρ) ∧
          (qbsAnalyticG2 R' μ * cooperatorDensity ρ - qbsAnalyticG0 R' μ) ^ 2 =
            qbsAnalyticG1 R' μ) := by
  let x := cooperatorDensity ρ
  have hx1' : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have hφ_eq : defectorDensity ρ = 1 - x := by
    have hadd := cooperatorDensity_add_defectorDensity ρ
    rw [hsum] at hadd; dsimp [x]; linarith
  have hφ0 : defectorDensity ρ ≠ 0 := hφ_eq ▸ hx1'
  constructor
  · intro h
    have hbal : qbsNegBalance R' ρ :=
      (qbs_cooperatorDeriv_eq_zero_iff hμ hx0 hφ0).mp (by rw [h .a, h .b, h .e, h .f]; norm_num)
    rw [qbsNegBalance_def, he, add_zero, add_zero] at hbal
    have hsum' : ρ .a + ρ .c + ρ .f = 1 := by
      rw [sum_pairType, hb, hd, he] at hsum; linarith
    have hx_eq : x = ρ .a + ρ .f / 2 := by
      dsimp [x]; rw [cooperatorDensity_def, hb, he]; ring
    have hdiff : ρ .a - ρ .c = 2 * x - 1 := by linarith
    have hρ : ρ = qbsAnalyticRho R' x := by
      funext i
      have ha_eq : ρ .a = (R' - 1) * (2 * x - 1) / (2 * R' - 1) := by
        rw [eq_div_iff hR2, ← hdiff]; linarith
      have hc_eq : ρ .c = -R' * (2 * x - 1) / (2 * R' - 1) := by
        rw [eq_div_iff hR2, ← hdiff]; linarith
      have hf_eq : ρ .f = 1 - (R' - 1) * (2 * x - 1) / (2 * R' - 1) +
          R' * (2 * x - 1) / (2 * R' - 1) := by
        have h1 : ρ .f = 1 - ρ .a - ρ .c := by linarith
        rw [h1, ha_eq, hc_eq]; field_simp [hR2]; ring
      cases i <;> simp [hb, hd, he, ha_eq, hc_eq, hf_eq]
    by_cases hx_half : 2 * x - 1 = 0
    · left
      have ha0 : ρ .a = 0 := by rw [hρ]; simp [hx_half]
      have hc0 : ρ .c = 0 := by rw [hρ]; simp [hx_half]
      exact ⟨ha0, hc0, by linarith⟩
    · right
      refine ⟨hρ, ?_⟩
      have ha := h .a
      rw [hρ, qbsRateRHS_qbsAnalyticRho_eq hx0 hx1' hR2 .a, div_eq_zero_iff] at ha
      have hden : x * (1 - x) * (2 * R' - 1) ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero hx0 hx1') (pow_ne_zero 2 hR2)
      have hnum : R' * (R' - 1) * (2 * x - 1) * qbsQuadPoly R' μ x = 0 := ha.resolve_right hden
      have hpoly : qbsQuadPoly R' μ x = 0 :=
        (mul_eq_zero.mp hnum).resolve_left
          (mul_ne_zero (mul_ne_zero hR0 (sub_ne_zero.mpr hR1)) hx_half)
      have hsq := qbsAnalytic_sq_sub_g1 R' μ x
      rw [hpoly, mul_zero] at hsq
      exact sub_eq_zero.mp hsq
  · rintro (⟨ha, hc, -⟩ | ⟨hρ, hsq⟩)
    · exact qbsRateRHS_eq_zero_of_absorbing μ R' ⟨ha, hc, he⟩
    · have hpoly : qbsQuadPoly R' μ (cooperatorDensity ρ) = 0 := by
        have hfac : 4 * μ * (2 * R' - 1) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hμ) hR2
        have hq := qbsAnalytic_sq_sub_g1 R' μ (cooperatorDensity ρ)
        rw [sub_eq_zero.mpr hsq] at hq
        exact (mul_eq_zero.mp hq.symm).resolve_left hfac
      intro i
      rw [hρ, qbsRateRHS_qbsAnalyticRho_eq hx0 hx1' hR2 i]
      cases i <;> simp only [hpoly, mul_zero, zero_div]

/-- Bidirectional characterization of the `R' = 1 / 2` boundary case with no positive links
(`ρ_b = ρ_d = ρ_e = 0`). -/
theorem qbsRateRHS_noPosLinks_half_eq_zero_iff {μ : ℝ} {ρ : PairType → ℝ}
    (hb : ρ .b = 0) (hd : ρ .d = 0) (he : ρ .e = 0)
    (hsum : ∑ i : PairType, ρ i = 1) (hμ : μ ≠ 0)
    (hx : cooperatorDensity ρ ≠ 0) (hφ : defectorDensity ρ ≠ 0) :
    (∀ i : PairType, qbsRateRHS μ (1 / 2) ρ i = 0) ↔
      cooperatorDensity ρ = 1 / 2 ∧ ρ .a = ρ .c ∧
        (ρ .a = 0 ∨ (μ ≠ 1 ∧ ρ .a = (μ - 2) / (4 * (μ - 1)))) := by
  have hsum' : ρ .a + ρ .c + ρ .f = 1 := by
    rw [sum_pairType, hb, hd, he] at hsum; linarith
  constructor
  · intro h
    have hbal : qbsNegBalance (1 / 2) ρ :=
      (qbs_cooperatorDeriv_eq_zero_iff hμ hx hφ).mp (by rw [h .a, h .b, h .e, h .f]; norm_num)
    rw [qbsNegBalance_def, he, add_zero, add_zero] at hbal
    have hac : ρ .a = ρ .c := by linarith
    have hf : ρ .f = 1 - 2 * ρ .a := by linarith
    have hx_half : cooperatorDensity ρ = 1 / 2 := by
      rw [cooperatorDensity_def, hb, he, hf]; ring
    have hφ_half : defectorDensity ρ = 1 / 2 := by
      rw [defectorDensity_def, hd, he, hf, ← hac]; ring
    have ha := h .a
    rw [qbsRateRHS_a, hx_half, hφ_half, ← hac, he, hf] at ha
    have hfac : (1 / 2 : ℝ) * ρ .a * ((μ - 2) - 4 * (μ - 1) * ρ .a) = 0 := by
      calc (1 / 2 : ℝ) * ρ .a * ((μ - 2) - 4 * (μ - 1) * ρ .a) =
          -(1 / 2) * ρ .a + (μ - 1) * (-(1 / 2 / (1 / 2)) * (ρ .a + 0) * ρ .a +
            (1 - 1 / 2) / (2 * (1 / 2)) * (ρ .a + 0) * (1 - 2 * ρ .a)) := by ring
        _ = 0 := ha
    refine ⟨hx_half, hac, ?_⟩
    rcases mul_eq_zero.mp hfac with h0 | hlin
    · left; exact (mul_eq_zero.mp h0).resolve_left (by norm_num)
    · right
      have hμ1 : μ ≠ 1 := by intro h1; rw [h1] at hlin; norm_num at hlin
      refine ⟨hμ1, ?_⟩
      rw [eq_div_iff (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hμ1))]; linarith
  · rintro ⟨hx_half, hac, hbranch⟩
    have hf : ρ .f = 1 - 2 * ρ .a := by
      rw [cooperatorDensity_def, hb, he] at hx_half; linarith
    have hφ_half : defectorDensity ρ = 1 / 2 := by
      rw [defectorDensity_def, hd, he, hf, ← hac]; ring
    rcases hbranch with ha0 | ⟨hμ1, ha_eq⟩
    · exact qbsRateRHS_eq_zero_of_absorbing μ (1 / 2) ⟨ha0, hac ▸ ha0, he⟩
    · intro i
      cases i <;> simp only [qbsRateRHS_a, qbsRateRHS_b, qbsRateRHS_c, qbsRateRHS_d,
        qbsRateRHS_e, qbsRateRHS_f, hb, hd, he, hx_half, hφ_half, ← hac, hf, ha_eq] <;>
        (field_simp [sub_ne_zero.mpr hμ1]; ring)

/-- Forward sufficiency: `qbsAnalyticRho R' (qbsAnalyticX R' μ)` is a stationary point of
`qbsRateRHS μ R'` whenever `0 ≤ g₁`, `g₂ ≠ 0`, and `x(R', μ) ∉ {0, 1}`. -/
theorem qbsRateRHS_qbsAnalyticX_eq_zero {μ R' : ℝ}
    (hg1 : 0 ≤ qbsAnalyticG1 R' μ) (hg2 : qbsAnalyticG2 R' μ ≠ 0)
    (hx0 : qbsAnalyticX R' μ ≠ 0) (hx1 : qbsAnalyticX R' μ ≠ 1) :
    ∀ i : PairType, qbsRateRHS μ R' (qbsAnalyticRho R' (qbsAnalyticX R' μ)) i = 0 := by
  have hg2' : 2 * μ * (2 * R' - 1) ≠ 0 := qbsAnalyticG2_eq R' μ ▸ hg2
  have hμ : μ ≠ 0 := fun h ↦ hg2' (by simp [h])
  have hR2 : 2 * R' - 1 ≠ 0 := fun h ↦ hg2' (by simp [h])
  have hsqrt : qbsAnalyticG2 R' μ * qbsAnalyticX R' μ - qbsAnalyticG0 R' μ =
      Real.sqrt (qbsAnalyticG1 R' μ) := by
    rw [qbsAnalyticX_def]; field_simp [hg2]; ring
  have hsq : (qbsAnalyticG2 R' μ * qbsAnalyticX R' μ - qbsAnalyticG0 R' μ) ^ 2 =
      qbsAnalyticG1 R' μ := by
    rw [hsqrt, Real.sq_sqrt hg1]
  have hpoly : qbsQuadPoly R' μ (qbsAnalyticX R' μ) = 0 := by
    have hq := qbsAnalytic_sq_sub_g1 R' μ (qbsAnalyticX R' μ)
    rw [sub_eq_zero.mpr hsq] at hq
    exact (mul_eq_zero.mp hq.symm).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hμ) hR2)
  intro i
  rw [qbsRateRHS_qbsAnalyticRho_eq hx0 (sub_ne_zero.mpr hx1.symm) hR2 i]
  cases i <;> simp [hpoly]

/-! ### 3. Critical Point `μ = 2`, Active Simplex Regime, Coupled State, and Plateau Limit -/

/-- At the critical mean degree `μ = 2`, `qbsAnalyticX R' 2 = 1 / 2` for every `R' ≠ 1 / 2`. -/
theorem qbsAnalyticX_two {R' : ℝ} (hR2 : 2 * R' - 1 ≠ 0) : qbsAnalyticX R' 2 = 1 / 2 := by
  rw [qbsAnalyticX_def, qbsAnalyticG0_eq, qbsAnalyticG1_def, qbsAnalyticG2_eq]
  have hg1 : 1 - 4 * R' + 4 * (2 - 1 : ℝ) ^ 2 * R' + 4 * R' ^ 2 -
      4 * (2 - 1 : ℝ) ^ 2 * R' ^ 2 = 1 := by ring
  rw [hg1, Real.sqrt_one]
  field_simp [hR2]; ring

/-- For all `R' ∈ (0, 1)` with `R' ≠ 1 / 2` and all `μ > 2`, `qbsAnalyticX R' μ` lies strictly
between `1 / 2` and `1 - R'` and induces a strictly positive active simplex equilibrium. -/
theorem qbsAnalyticRho_mem_densitySimplex_of_gt_two {R' μ : ℝ} (hR0 : 0 < R') (hR1 : R' < 1)
    (hR2 : R' ≠ 1 / 2) (hμ : 2 < μ) :
    let x := qbsAnalyticX R' μ
    let ρ := qbsAnalyticRho R' x
    0 < x ∧ x < 1 ∧ ρ ∈ densitySimplex ∧ 0 < ρ .a ∧ 0 < ρ .c ∧ 0 < ρ .f ∧
      ∀ i : PairType, qbsRateRHS μ R' ρ i = 0 := by
  have h1R : 0 < 1 - R' := sub_pos.mpr hR1
  have hR2_ne : 2 * R' - 1 ≠ 0 := fun h ↦ hR2 (by linarith)
  have hg1_nn : 0 ≤ qbsAnalyticG1 R' μ := qbsAnalyticG1_nonneg_of_Icc hR0.le hR1.le μ
  have hsq_lt : Real.sqrt (qbsAnalyticG1 R' μ) < μ - 1 := by
    rw [Real.sqrt_lt' (by linarith)]
    have hdiff : (μ - 1) ^ 2 - qbsAnalyticG1 R' μ =
        ((μ - 1) ^ 2 - 1) * (1 - 2 * R') ^ 2 := by
      rw [qbsAnalyticG1_eq]; ring
    have hμ1 : 0 < (μ - 1) ^ 2 - 1 := by nlinarith
    have hR2_sq : 0 < (1 - 2 * R') ^ 2 := sq_pos_of_ne_zero (fun h ↦ hR2 (by linarith))
    linarith [mul_pos hμ1 hR2_sq]
  have hsq_gt : 4 * μ * R' * (1 - R') - 1 < Real.sqrt (qbsAnalyticG1 R' μ) := by
    by_cases hneg : 4 * μ * R' * (1 - R') - 1 < 0
    · exact hneg.trans_le (Real.sqrt_nonneg _)
    · have hnn : 0 ≤ 4 * μ * R' * (1 - R') - 1 := not_lt.mp hneg
      rw [← Real.sqrt_sq hnn]
      refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
      have hdiff : qbsAnalyticG1 R' μ - (4 * μ * R' * (1 - R') - 1) ^ 2 =
          4 * μ ^ 2 * R' * (1 - R') * (1 - 2 * R') ^ 2 := by
        rw [qbsAnalyticG1_eq]; ring
      have hR2_sq : 0 < (1 - 2 * R') ^ 2 := sq_pos_of_ne_zero (fun h ↦ hR2 (by linarith))
      have hpos : 0 < 4 * μ ^ 2 * R' * (1 - R') * (1 - 2 * R') ^ 2 := by positivity
      linarith
  have hnum_lt : qbsAnalyticG0 R' μ + Real.sqrt (qbsAnalyticG1 R' μ) <
      qbsAnalyticG2 R' μ / 2 := by
    rw [qbsAnalyticG0_eq, qbsAnalyticG2_eq]; linarith
  have hnum_gt : (1 - R') * qbsAnalyticG2 R' μ <
      qbsAnalyticG0 R' μ + Real.sqrt (qbsAnalyticG1 R' μ) := by
    rw [qbsAnalyticG0_eq, qbsAnalyticG2_eq]
    have hid : (1 - R') * (2 * μ * (2 * R' - 1)) =
        1 + 2 * (R' - 1) * μ + (4 * μ * R' * (1 - R') - 1) := by ring
    linarith
  have hg2_ne : qbsAnalyticG2 R' μ ≠ 0 := by
    rw [qbsAnalyticG2_eq]; exact mul_ne_zero (mul_ne_zero two_ne_zero (by linarith)) hR2_ne
  let x := qbsAnalyticX R' μ
  let ρ := qbsAnalyticRho R' x
  have hx_lt_one : x < 1 ∧ 0 < x ∧ 0 < ρ .a ∧ 0 < ρ .c ∧ 0 < ρ .f := by
    rcases lt_or_gt_of_ne hR2 with hlt | hgt
    · have hg2_neg : qbsAnalyticG2 R' μ < 0 := by
        rw [qbsAnalyticG2_eq]; nlinarith
      have hx_gt : 1 / 2 < x := by
        dsimp [x]; rw [qbsAnalyticX_def, lt_div_iff_of_neg hg2_neg]; linarith
      have hx_lt : x < 1 - R' := by
        dsimp [x]; rw [qbsAnalyticX_def, div_lt_iff_of_neg hg2_neg]; linarith
      have h12 : 0 < 1 - 2 * R' := by linarith
      have ha : 0 < ρ .a := by
        dsimp [ρ]; rw [qbsAnalyticRho_a, show (R' - 1) * (2 * x - 1) / (2 * R' - 1) =
          (1 - R') * (2 * x - 1) / (1 - 2 * R') by rw [div_eq_div_iff hR2_ne h12.ne']; ring]
        exact div_pos (mul_pos h1R (by linarith)) h12
      have hc : 0 < ρ .c := by
        dsimp [ρ]; rw [qbsAnalyticRho_c, show -R' * (2 * x - 1) / (2 * R' - 1) =
          R' * (2 * x - 1) / (1 - 2 * R') by rw [div_eq_div_iff hR2_ne h12.ne']; ring]
        exact div_pos (mul_pos hR0 (by linarith)) h12
      have hf : 0 < ρ .f := by
        dsimp [ρ]; rw [qbsAnalyticRho_f_eq, show 1 + (2 * x - 1) / (2 * R' - 1) =
          2 * (1 - R' - x) / (1 - 2 * R') by field_simp [hR2_ne, h12.ne']; ring]
        exact div_pos (mul_pos zero_lt_two (by linarith)) h12
      exact ⟨by linarith, by linarith, ha, hc, hf⟩
    · have hg2_pos : 0 < qbsAnalyticG2 R' μ := by
        rw [qbsAnalyticG2_eq]; nlinarith
      have hx_lt : x < 1 / 2 := by
        dsimp [x]; rw [qbsAnalyticX_def, div_lt_iff₀ hg2_pos]; linarith
      have hx_gt : 1 - R' < x := by
        dsimp [x]; rw [qbsAnalyticX_def, lt_div_iff₀ hg2_pos]; linarith
      have h21 : 0 < 2 * R' - 1 := by linarith
      have ha : 0 < ρ .a := by
        dsimp [ρ]; rw [qbsAnalyticRho_a, show (R' - 1) * (2 * x - 1) / (2 * R' - 1) =
          (1 - R') * (1 - 2 * x) / (2 * R' - 1) by ring]
        exact div_pos (mul_pos h1R (by linarith)) h21
      have hc : 0 < ρ .c := by
        dsimp [ρ]; rw [qbsAnalyticRho_c, show -R' * (2 * x - 1) / (2 * R' - 1) =
          R' * (1 - 2 * x) / (2 * R' - 1) by ring]
        exact div_pos (mul_pos hR0 (by linarith)) h21
      have hf : 0 < ρ .f := by
        dsimp [ρ]; rw [qbsAnalyticRho_f_eq, show 1 + (2 * x - 1) / (2 * R' - 1) =
          2 * (x - (1 - R')) / (2 * R' - 1) by field_simp [hR2_ne]; ring]
        exact div_pos (mul_pos zero_lt_two (by linarith)) h21
      exact ⟨by linarith, by linarith, ha, hc, hf⟩
  rcases hx_lt_one with ⟨hx1, hx0, ha, hc, hf⟩
  have hsimp : ρ ∈ densitySimplex := by
    rw [mem_densitySimplex_iff]
    refine ⟨fun i ↦ ?_, qbsAnalyticRho_sum R' x⟩
    cases i
    · exact ha.le
    · dsimp only [ρ]; rw [qbsAnalyticRho_b]
    · exact hc.le
    · dsimp only [ρ]; rw [qbsAnalyticRho_d]
    · dsimp only [ρ]; rw [qbsAnalyticRho_e]
    · exact hf.le
  exact ⟨hx0, hx1, hsimp, ha, hc, hf,
    qbsRateRHS_qbsAnalyticX_eq_zero hg1_nn hg2_ne hx0.ne' hx1.ne⟩

/-- Coupled stationary resource equation for the closed-form `QBS` branch. -/
def qbsCoupledSteady (eC eD R' μ : ℝ) : Prop :=
  coupledResourceSteady eC eD R' (qbsAnalyticX R' μ)

/-- Definitional unfolding of `qbsCoupledSteady`. -/
theorem qbsCoupledSteady_def (eC eD R' μ : ℝ) :
    qbsCoupledSteady eC eD R' μ ↔ coupledResourceSteady eC eD R' (qbsAnalyticX R' μ) := by rfl

/-- Explicit algebraic form `1 - (1 - eC) * R' - qbsAnalyticX R' μ * (eC - eD) - eD = 0`
of `qbsCoupledSteady`. -/
theorem qbsCoupledSteady_iff (eC eD R' μ : ℝ) :
    qbsCoupledSteady eC eD R' μ ↔
      1 - (1 - eC) * R' - qbsAnalyticX R' μ * (eC - eD) - eD = 0 := by
  rw [qbsCoupledSteady_def, coupledResourceSteady_def]

/-- **High-connectivity plateau limit** (Section 3.2, Appendix D.1, Fig. 9(A)): for every
`R' ∈ (0, 1) \ {1 / 2}`, `qbsAnalyticX R' μ → √(1 - R') / (√R' + √(1 - R'))` as `μ → ∞`. -/
theorem qbsAnalyticX_tendsto_atTop {R' : ℝ} (hR0 : 0 < R') (hR1 : R' < 1) (hR2 : R' ≠ 1 / 2) :
    Filter.Tendsto (fun μ ↦ qbsAnalyticX R' μ) Filter.atTop
      (nhds (Real.sqrt (1 - R') / (Real.sqrt R' + Real.sqrt (1 - R')))) := by
  have h1R : 0 < 1 - R' := sub_pos.mpr hR1
  have hR2_ne : 2 * R' - 1 ≠ 0 := fun h ↦ hR2 (by linarith)
  let h : ℝ → ℝ := fun μ ↦
    (μ⁻¹ + 2 * (R' - 1) +
      Real.sqrt ((1 - 2 * R') ^ 2 * (μ⁻¹) ^ 2 + 4 * (1 - μ⁻¹) ^ 2 * R' * (1 - R'))) /
    (2 * (2 * R' - 1))
  have hev : ∀ᶠ μ in Filter.atTop, h μ = qbsAnalyticX R' μ := by
    filter_upwards [Filter.Ioi_mem_atTop (0 : ℝ)] with μ hμ
    have hμ0 : μ ≠ 0 := ne_of_gt hμ
    have hg1_nn : 0 ≤ qbsAnalyticG1 R' μ := qbsAnalyticG1_nonneg_of_Icc hR0.le hR1.le μ
    have hg0_div : qbsAnalyticG0 R' μ / μ = μ⁻¹ + 2 * (R' - 1) := by
      rw [qbsAnalyticG0_eq]; field_simp [hμ0]
    have hg1_div : Real.sqrt (qbsAnalyticG1 R' μ) / μ =
        Real.sqrt ((1 - 2 * R') ^ 2 * (μ⁻¹) ^ 2 + 4 * (1 - μ⁻¹) ^ 2 * R' * (1 - R')) := by
      have hid : qbsAnalyticG1 R' μ / μ ^ 2 =
          (1 - 2 * R') ^ 2 * (μ⁻¹) ^ 2 + 4 * (1 - μ⁻¹) ^ 2 * R' * (1 - R') := by
        rw [qbsAnalyticG1_eq]; field_simp [hμ0]
      rw [← hid, Real.sqrt_div hg1_nn, Real.sqrt_sq hμ.le]
    dsimp only [h]
    rw [← hg0_div, ← hg1_div, qbsAnalyticX_def, qbsAnalyticG2_eq]
    field_simp [hμ0, hR2_ne]
  have hinv : Filter.Tendsto (fun μ : ℝ ↦ μ⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero
  have hrad : Filter.Tendsto
      (fun μ : ℝ ↦ (1 - 2 * R') ^ 2 * (μ⁻¹) ^ 2 + 4 * (1 - μ⁻¹) ^ 2 * R' * (1 - R'))
      Filter.atTop (nhds (4 * R' * (1 - R'))) := by
    have hlim : (1 - 2 * R') ^ 2 * (0 : ℝ) ^ 2 + 4 * (1 - 0) ^ 2 * R' * (1 - R') =
        4 * R' * (1 - R') := by ring
    rw [← hlim]
    exact (tendsto_const_nhds.mul (hinv.pow 2)).add
      (((tendsto_const_nhds.mul ((tendsto_const_nhds.sub hinv).pow 2)).mul
        tendsto_const_nhds).mul tendsto_const_nhds)
  have hnum : Filter.Tendsto
      (fun μ : ℝ ↦ μ⁻¹ + 2 * (R' - 1) +
        Real.sqrt ((1 - 2 * R') ^ 2 * (μ⁻¹) ^ 2 + 4 * (1 - μ⁻¹) ^ 2 * R' * (1 - R')))
      Filter.atTop (nhds (2 * (R' - 1) + Real.sqrt (4 * R' * (1 - R')))) := by
    have h0 : (0 : ℝ) + 2 * (R' - 1) + Real.sqrt (4 * R' * (1 - R')) =
        2 * (R' - 1) + Real.sqrt (4 * R' * (1 - R')) := by ring
    rw [← h0]
    exact (hinv.add tendsto_const_nhds).add hrad.sqrt
  have htend : Filter.Tendsto h Filter.atTop
      (nhds ((2 * (R' - 1) + Real.sqrt (4 * R' * (1 - R'))) / (2 * (2 * R' - 1)))) :=
    hnum.div_const (2 * (2 * R' - 1))
  have hlim_eq : (2 * (R' - 1) + Real.sqrt (4 * R' * (1 - R'))) / (2 * (2 * R' - 1)) =
      Real.sqrt (1 - R') / (Real.sqrt R' + Real.sqrt (1 - R')) := by
    have h4 : Real.sqrt (4 * R' * (1 - R')) = 2 * Real.sqrt R' * Real.sqrt (1 - R') := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two, mul_assoc]
    have hsum_pos : 0 < Real.sqrt R' + Real.sqrt (1 - R') :=
      add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hR0) (Real.sqrt_nonneg _)
    rw [h4, div_eq_div_iff (mul_ne_zero two_ne_zero hR2_ne) hsum_pos.ne']
    have hsqR : Real.sqrt R' ^ 2 = R' := Real.sq_sqrt hR0.le
    have hsq1R : Real.sqrt (1 - R') ^ 2 = 1 - R' := Real.sq_sqrt h1R.le
    have hsum1 : Real.sqrt R' ^ 2 + Real.sqrt (1 - R') ^ 2 = 1 := by rw [hsqR, hsq1R]; ring
    calc (2 * (R' - 1) + 2 * Real.sqrt R' * Real.sqrt (1 - R')) *
          (Real.sqrt R' + Real.sqrt (1 - R'))
      _ = 2 * (-Real.sqrt (1 - R') ^ 2 + Real.sqrt R' * Real.sqrt (1 - R')) *
            (Real.sqrt R' + Real.sqrt (1 - R')) := by rw [hsq1R]; ring
      _ = Real.sqrt (1 - R') * (2 * (2 * Real.sqrt R' ^ 2 - 1)) +
            2 * Real.sqrt (1 - R') * (1 - (Real.sqrt R' ^ 2 + Real.sqrt (1 - R') ^ 2)) := by ring
      _ = Real.sqrt (1 - R') * (2 * (2 * Real.sqrt R' ^ 2 - 1)) := by rw [hsum1]; ring
      _ = Real.sqrt (1 - R') * (2 * (2 * R' - 1)) := by rw [hsqR]
  rw [hlim_eq] at htend
  exact htend.congr' hev

/-! ### 4. Concrete Rational Active Witnesses and Line-866 Source Discrepancy Witness -/

/-- Closed-form evaluation `qbsAnalyticX (1 / 4) 5 = 3 / 5`. -/
theorem qbsAnalyticX_quarter_five : qbsAnalyticX (1 / 4) 5 = 3 / 5 := by
  rw [qbsAnalyticX_def, qbsAnalyticG0_def, qbsAnalyticG1_def, qbsAnalyticG2_def]
  have hg1 : (1 - 4 * (1 / 4 : ℝ) + 4 * (5 - 1) ^ 2 * (1 / 4) + 4 * (1 / 4) ^ 2 -
      4 * (5 - 1) ^ 2 * (1 / 4) ^ 2) = (7 / 2) ^ 2 := by norm_num
  rw [hg1, Real.sqrt_sq (by norm_num)]
  norm_num

/-- **First rational active and coupled `QBS` witness** at
`R' = 1 / 4, μ = 5, eC = 1 / 2, eD = 23 / 16` (`x = 3 / 5`,
`ρ = (3 / 10, 0, 1 / 10, 0, 0, 3 / 5)`). -/
theorem qbs_active_coupled_witness_one :
    let p : ResourceParams := ⟨1, 1, 1 / 2, 23 / 16⟩
    let x : ℝ := qbsAnalyticX (1 / 4) 5
    let ρ : PairType → ℝ := qbsAnalyticRho (1 / 4) x
    p.IsValid ∧ x = 3 / 5 ∧ ρ ∈ densitySimplex ∧ 0 < ρ .a ∧ 0 < ρ .c ∧ 0 < ρ .f ∧
      (∀ i : PairType, qbsRateRHS 5 (1 / 4) ρ i = 0) ∧
      qbsCoupledSteady (1 / 2) (23 / 16) (1 / 4) 5 := by
  intro p x ρ
  have hx : x = 3 / 5 := qbsAnalyticX_quarter_five
  have hvalid : p.IsValid := by rw [ResourceParams.isValid_def]; norm_num [p]
  have ha : 0 < ρ .a := by dsimp [ρ]; rw [hx, qbsAnalyticRho_a]; norm_num
  have hc : 0 < ρ .c := by dsimp [ρ]; rw [hx, qbsAnalyticRho_c]; norm_num
  have hf : 0 < ρ .f := by dsimp [ρ]; rw [hx, qbsAnalyticRho_f]; norm_num
  have hsimp : ρ ∈ densitySimplex := by
    rw [mem_densitySimplex_iff]
    refine ⟨fun i ↦ ?_, qbsAnalyticRho_sum (1 / 4) x⟩
    cases i
    · exact ha.le
    · dsimp only [ρ]; rw [qbsAnalyticRho_b]
    · exact hc.le
    · dsimp only [ρ]; rw [qbsAnalyticRho_d]
    · dsimp only [ρ]; rw [qbsAnalyticRho_e]
    · exact hf.le
  have hrate : ∀ i : PairType, qbsRateRHS 5 (1 / 4) ρ i = 0 :=
    qbsRateRHS_qbsAnalyticX_eq_zero (qbsAnalyticG1_nonneg_of_Icc (by norm_num) (by norm_num) 5)
      (by rw [qbsAnalyticG2_eq]; norm_num) (by dsimp only [x] at hx; rw [hx]; norm_num)
      (by dsimp only [x] at hx; rw [hx]; norm_num)
  have hcpl : qbsCoupledSteady (1 / 2) (23 / 16) (1 / 4) 5 := by
    rw [qbsCoupledSteady_iff, qbsAnalyticX_quarter_five]; norm_num
  exact ⟨hvalid, hx, hsimp, ha, hc, hf, hrate, hcpl⟩

/-- Closed-form evaluation `qbsAnalyticX (3 / 10) 6 = 7 / 12`. -/
theorem qbsAnalyticX_threeTenths_six : qbsAnalyticX (3 / 10) 6 = 7 / 12 := by
  rw [qbsAnalyticX_def, qbsAnalyticG0_def, qbsAnalyticG1_def, qbsAnalyticG2_def]
  have hg1 : (1 - 4 * (3 / 10 : ℝ) + 4 * (6 - 1) ^ 2 * (3 / 10) + 4 * (3 / 10) ^ 2 -
      4 * (6 - 1) ^ 2 * (3 / 10) ^ 2) = (23 / 5) ^ 2 := by norm_num
  rw [hg1, Real.sqrt_sq (by norm_num)]
  norm_num

/-- **Second rational active and coupled `QBS` witness** at
`R' = 3 / 10, μ = 6, eC = 0, eD = 42 / 25` (`x = 7 / 12`,
`ρ = (7 / 24, 0, 1 / 8, 0, 0, 7 / 12)`). -/
theorem qbs_active_coupled_witness_two :
    let p : ResourceParams := ⟨1, 1, 0, 42 / 25⟩
    let x : ℝ := qbsAnalyticX (3 / 10) 6
    let ρ : PairType → ℝ := qbsAnalyticRho (3 / 10) x
    p.IsValid ∧ x = 7 / 12 ∧ ρ ∈ densitySimplex ∧ 0 < ρ .a ∧ 0 < ρ .c ∧ 0 < ρ .f ∧
      (∀ i : PairType, qbsRateRHS 6 (3 / 10) ρ i = 0) ∧
      qbsCoupledSteady 0 (42 / 25) (3 / 10) 6 := by
  intro p x ρ
  have hx : x = 7 / 12 := qbsAnalyticX_threeTenths_six
  have hvalid : p.IsValid := by rw [ResourceParams.isValid_def]; norm_num [p]
  have ha : 0 < ρ .a := by dsimp [ρ]; rw [hx, qbsAnalyticRho_a]; norm_num
  have hc : 0 < ρ .c := by dsimp [ρ]; rw [hx, qbsAnalyticRho_c]; norm_num
  have hf : 0 < ρ .f := by dsimp [ρ]; rw [hx, qbsAnalyticRho_f]; norm_num
  have hsimp : ρ ∈ densitySimplex := by
    rw [mem_densitySimplex_iff]
    refine ⟨fun i ↦ ?_, qbsAnalyticRho_sum (3 / 10) x⟩
    cases i
    · exact ha.le
    · dsimp only [ρ]; rw [qbsAnalyticRho_b]
    · exact hc.le
    · dsimp only [ρ]; rw [qbsAnalyticRho_d]
    · dsimp only [ρ]; rw [qbsAnalyticRho_e]
    · exact hf.le
  have hrate : ∀ i : PairType, qbsRateRHS 6 (3 / 10) ρ i = 0 :=
    qbsRateRHS_qbsAnalyticX_eq_zero (qbsAnalyticG1_nonneg_of_Icc (by norm_num) (by norm_num) 6)
      (by rw [qbsAnalyticG2_eq]; norm_num) (by dsimp only [x] at hx; rw [hx]; norm_num)
      (by dsimp only [x] at hx; rw [hx]; norm_num)
  have hcpl : qbsCoupledSteady 0 (42 / 25) (3 / 10) 6 := by
    rw [qbsCoupledSteady_iff, qbsAnalyticX_threeTenths_six]; norm_num
  exact ⟨hvalid, hx, hsimp, ha, hc, hf, hrate, hcpl⟩

/-- **Boundary `R' = 1 / 2` active witness** at `μ = 3` and
`ρ = (1 / 8, 0, 1 / 8, 0, 0, 3 / 4)` (`x = 1 / 2`, `qbsRateRHS 3 (1 / 2) ρ = 0`). -/
theorem qbs_half_boundary_witness :
    let ρ : PairType → ℝ := fun i ↦ match i with
      | .a | .c => 1 / 8
      | .f => 3 / 4
      | .b | .d | .e => 0
    ρ ∈ densitySimplex ∧ cooperatorDensity ρ = 1 / 2 ∧
      ∀ i : PairType, qbsRateRHS 3 (1 / 2) ρ i = 0 := by
  intro ρ
  have hsimp : ρ ∈ densitySimplex := by
    rw [mem_densitySimplex_iff]
    refine ⟨fun i ↦ by cases i <;> norm_num [ρ], by simp [sum_pairType, ρ]; norm_num⟩
  have hx : cooperatorDensity ρ = 1 / 2 := by simp [cooperatorDensity_def, ρ]; norm_num
  have hφ : defectorDensity ρ = 1 / 2 := by simp [defectorDensity_def, ρ]; norm_num
  have hrate : ∀ i : PairType, qbsRateRHS 3 (1 / 2) ρ i = 0 :=
    (qbsRateRHS_noPosLinks_half_eq_zero_iff rfl rfl rfl ((mem_densitySimplex_iff ρ).mp hsimp).2
      (by norm_num) (by rw [hx]; norm_num) (by rw [hφ]; norm_num)).mpr
      ⟨hx, rfl, Or.inr ⟨by norm_num, by norm_num [ρ]⟩⟩
  exact ⟨hsimp, hx, hrate⟩

/-- **Source discrepancy witness**: at the stationary active profile
`ρ = qbsAnalyticRho (1 / 4) (3 / 5)` (`R' = 1 / 4, μ = 5`), `qbsStationarySystem` holds, yet the
literal formula printed with `ρ .c - ρ .e / 2` evaluates to `9 / 40 ≠ 0`. -/
theorem qbs_line866_literal_nonzero :
    let R' : ℝ := 1 / 4
    let μ : ℝ := 5
    let ρ : PairType → ℝ := qbsAnalyticRho R' (3 / 5)
    let x := cooperatorDensity ρ
    let φ := defectorDensity ρ
    qbsStationarySystem μ R' ρ ∧
      R' * ρ .a + (1 - R') * ρ .c + (μ - 1) * R' * (ρ .a + ρ .e) *
        ((1 / x) * (ρ .a - ρ .f / 2) + (1 / φ) * (ρ .c - ρ .e / 2)) = 9 / 40 := by
  intro R' μ ρ x φ
  have hsum : ∑ i : PairType, ρ i = 1 := qbsAnalyticRho_sum R' (3 / 5)
  have hx : x = 3 / 5 := cooperatorDensity_qbsAnalyticRho (by norm_num [R']) (3 / 5)
  have hφ : φ = 2 / 5 := by
    have h := defectorDensity_qbsAnalyticRho (R' := R') (by norm_num [R']) (3 / 5)
    linarith
  have hrate : ∀ i : PairType, qbsRateRHS μ R' ρ i = 0 := by
    dsimp only [μ, R', ρ]; rw [← qbsAnalyticX_quarter_five]
    exact qbs_active_coupled_witness_one.2.2.2.2.2.2.1
  have hstat : qbsStationarySystem μ R' ρ :=
    (qbsRateRHS_eq_zero_iff_stationarySystem hsum (by norm_num)
      (by dsimp only [x] at hx; rw [hx]; norm_num)
      (by dsimp only [φ] at hφ; rw [hφ]; norm_num)).mp hrate
  refine ⟨hstat, ?_⟩
  simp only [ρ, x, φ, hx, hφ, qbsAnalyticRho_a, qbsAnalyticRho_c, qbsAnalyticRho_e,
    qbsAnalyticRho_f]
  norm_num [R', μ]

end

end

end Papers.arxiv_2403_10938
