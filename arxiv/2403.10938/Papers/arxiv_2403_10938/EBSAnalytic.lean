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
public import Papers.arxiv_2403_10938.ResourceAndNS
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Analytical Steady-State Solution for the Evolving Binary State (`EBS`) Rate Equations

Formalizes the exact analytical steady-state theory of the `EBS` macroscopic rate equations
(Appendix D.2) and its coupling to normalized logistic resource
dynamics (Section 3.3, Eq. `\label{R_mu_e_CD}`), all proved under standard Lean axioms from
`Draft.tex` (`arXiv:2403.10938v1`).

## Main declarations

* `Papers.arxiv_2403_10938.ebsNegBalance`, `ebs_cooperatorDeriv_eq_zero_iff`,
  `ebsStationarySystem`, `ebsRateRHS_eq_zero_iff_stationarySystem`: stationary balance relation
  `\label{ce_ae}` and 8-equation stationary reduction `\label{RE_set_inv}`.
* `Papers.arxiv_2403_10938.ebsAnalyticG0`, `ebsAnalyticG1`, `ebsAnalyticG2`, `ebsAnalyticX`,
  `ebsAnalyticDen`, `ebsQuadResidual`, `ebsAnalyticRho`: closed-form polynomials, quadratic
  residual, and explicit steady-state pair-connection densities.
* `Papers.arxiv_2403_10938.ebsRateRHS_ebsAnalyticX_eq_zero`: forward sufficiency proving
  `ebsAnalyticRho R' (ebsAnalyticX R' μ)` is an exact zero of `ebsRateRHS μ R'`.
* `Papers.arxiv_2403_10938.ebsRateRHS_eq_zero_implies_analytic`: backward necessity proving
  every active steady state on `0 < R' < 1`, `1 < μ`, `0 < x < 1`, `0 < ρ .a + ρ .e` with
  nonvanishing denominator satisfies `ρ = ebsAnalyticRho R' x` and the `g_0, g_1, g_2` quadratic.
* `Papers.arxiv_2403_10938.ebsCoupledSteady`, `ebsAnalytic_active_coupled_witness`: coupled
  resource steady-state equation `\label{R_mu_e_CD}` and non-degenerate all-positive rational
  witness at `R' = 1 / 3`, `μ = 155 / 14`, `eC = 1 / 2`, `eD = 4 / 3`.

## Source correspondence

Formalizes `Draft.tex` (`arXiv:2403.10938v1`), Appendix D.2
(`\label{Appendix_Analytic_EBS}`, lines 903--968: Eqs. `\label{x_derivative}`) and Section 3.3.

## Formalization notes

In `Draft.tex` lines 944--945, the formula for `g_0(R', μ)` prints unprimed `R`
in `- 7 R^2` and `- 4 q R^5` instead of `R'`; reading `R` as `R'` matches the unnormalized
coefficient convention `T = K = 1` of the section (`ebsAnalyticG0`) and makes
`ebs_quadratic_identity` and `ebsRateRHS_ebsAnalyticX_eq_zero` hold identically.
-/

namespace Papers.arxiv_2403_10938

noncomputable section

public section

/-! ### 1. Stationary Balance and 8-Equation Reduction -/

/-- Stationary balance between negative pair-connection densities `\label{ce_ae}`:
`(1 - R') * (ρ .c + ρ .e / 2) = R' * (ρ .a + ρ .e)`. -/
def ebsNegBalance (R' : ℝ) (ρ : PairType → ℝ) : Prop :=
  (1 - R') * (ρ .c + ρ .e / 2) = R' * (ρ .a + ρ .e)

/-- Definitional unfolding of `ebsNegBalance`. -/
theorem ebsNegBalance_def (R' : ℝ) (ρ : PairType → ℝ) :
    ebsNegBalance R' ρ ↔ (1 - R') * (ρ .c + ρ .e / 2) = R' * (ρ .a + ρ .e) := by rfl

/-- On states with `μ ≠ 0`, `cooperatorDensity ρ ≠ 0`, and `defectorDensity ρ ≠ 0`,
stationarity of `cooperatorDensity` under `ebsRateRHS` is equivalent to `ebsNegBalance`. -/
theorem ebs_cooperatorDeriv_eq_zero_iff (μ R' : ℝ) {ρ : PairType → ℝ}
    (hμ : μ ≠ 0) (hx : cooperatorDensity ρ ≠ 0) (hφ : defectorDensity ρ ≠ 0) :
    ebsRateRHS μ R' ρ .a + ebsRateRHS μ R' ρ .b +
        (ebsRateRHS μ R' ρ .e + ebsRateRHS μ R' ρ .f) / 2 = 0 ↔
      ebsNegBalance R' ρ := by
  rw [ebs_cooperatorDensity_deriv μ R' hx hφ, mul_eq_zero, or_iff_right hμ,
    ebsNegBalance_def]
  constructor <;> intro h <;> linarith

/-- The 8-equation stationary system `\label{RE_set_inv}` (lines 920--935) obtained by
substituting `\label{ce_ae}` and appending the total-density normalization constraint. -/
def ebsStationarySystem (μ R' : ℝ) (ρ : PairType → ℝ) : Prop :=
  let x := cooperatorDensity ρ;
  let φ := defectorDensity ρ;
  let s := (μ - 1) * R' * (ρ .a + ρ .e);
  (-ρ .a + s * (-ρ .a / x + ρ .f / (2 * φ)) = 0) ∧
  ((1 - R') * ρ .a + ((1 - R') / 2) * ρ .e + s * (-ρ .b / x + ρ .e / (2 * φ)) = 0) ∧
  (-ρ .c + s * (ρ .f / (2 * x) - ρ .c / φ) = 0) ∧
  (R' * ρ .c + R' * ρ .e + s * (ρ .e / (2 * x) - ρ .d / φ) = 0) ∧
  (-ρ .e + s * ((ρ .b - ρ .e / 2) / x + (ρ .d - ρ .e / 2) / φ) = 0) ∧
  (R' * ρ .a + (1 - R') * (ρ .c + ρ .e / 2) +
    s * ((ρ .a - ρ .f / 2) / x + (ρ .c - ρ .f / 2) / φ) = 0) ∧
  (μ * (-(R' / 2) * (ρ .a + ρ .e) + ((1 - R') / 2) * (ρ .c + ρ .e / 2)) = 0) ∧
  (-1 + ρ .a + ρ .b + ρ .c + ρ .d + ρ .e + ρ .f = 0)

/-- Definitional unfolding of `ebsStationarySystem`. -/
theorem ebsStationarySystem_def (μ R' : ℝ) (ρ : PairType → ℝ) :
    ebsStationarySystem μ R' ρ ↔
      let x := cooperatorDensity ρ;
      let φ := defectorDensity ρ;
      let s := (μ - 1) * R' * (ρ .a + ρ .e);
      (-ρ .a + s * (-ρ .a / x + ρ .f / (2 * φ)) = 0) ∧
      ((1 - R') * ρ .a + ((1 - R') / 2) * ρ .e + s * (-ρ .b / x + ρ .e / (2 * φ)) = 0) ∧
      (-ρ .c + s * (ρ .f / (2 * x) - ρ .c / φ) = 0) ∧
      (R' * ρ .c + R' * ρ .e + s * (ρ .e / (2 * x) - ρ .d / φ) = 0) ∧
      (-ρ .e + s * ((ρ .b - ρ .e / 2) / x + (ρ .d - ρ .e / 2) / φ) = 0) ∧
      (R' * ρ .a + (1 - R') * (ρ .c + ρ .e / 2) +
        s * ((ρ .a - ρ .f / 2) / x + (ρ .c - ρ .f / 2) / φ) = 0) ∧
      (μ * (-(R' / 2) * (ρ .a + ρ .e) + ((1 - R') / 2) * (ρ .c + ρ .e / 2)) = 0) ∧
      (-1 + ρ .a + ρ .b + ρ .c + ρ .d + ρ .e + ρ .f = 0) := by rfl

private theorem ebsRateRHS_eq_of_negBalance (μ R' : ℝ) {ρ : PairType → ℝ}
    (hbal : ebsNegBalance R' ρ) (i : PairType) :
    ebsRateRHS μ R' ρ i =
      let x := cooperatorDensity ρ;
      let φ := defectorDensity ρ;
      let s := (μ - 1) * R' * (ρ .a + ρ .e);
      match i with
      | .a => -ρ .a + s * (-ρ .a / x + ρ .f / (2 * φ))
      | .b => (1 - R') * ρ .a + ((1 - R') / 2) * ρ .e + s * (-ρ .b / x + ρ .e / (2 * φ))
      | .c => -ρ .c + s * (ρ .f / (2 * x) - ρ .c / φ)
      | .d => R' * ρ .c + R' * ρ .e + s * (ρ .e / (2 * x) - ρ .d / φ)
      | .e => -ρ .e + s * ((ρ .b - ρ .e / 2) / x + (ρ .d - ρ .e / 2) / φ)
      | .f => R' * ρ .a + (1 - R') * (ρ .c + ρ .e / 2) +
          s * ((ρ .a - ρ .f / 2) / x + (ρ .c - ρ .f / 2) / φ) := by
  rw [ebsNegBalance_def] at hbal
  have h1 : (1 - R') * (ρ .c + ρ .e / 2) = R' * (ρ .a + ρ .e) := hbal
  cases i <;> dsimp only
  · simp only [ebsRateRHS_a]
    calc -ρ .a + (μ - 1) * (-(R' / cooperatorDensity ρ) * (ρ .a + ρ .e) * ρ .a +
          (1 - R') / (2 * defectorDensity ρ) * (ρ .c + ρ .e / 2) * ρ .f)
        = -ρ .a + (μ - 1) * (-(R' * (ρ .a + ρ .e)) * (ρ .a / cooperatorDensity ρ) +
            ((1 - R') * (ρ .c + ρ .e / 2)) * (ρ .f / (2 * defectorDensity ρ))) := by ring
      _ = _ := by rw [h1]; ring
  · simp only [ebsRateRHS_b]
    calc (1 - R') * ρ .a + (1 - R') / 2 * ρ .e +
          (μ - 1) * (-(R' / cooperatorDensity ρ) * (ρ .a + ρ .e) * ρ .b +
            (1 - R') / (2 * defectorDensity ρ) * (ρ .c + ρ .e / 2) * ρ .e)
        = (1 - R') * ρ .a + (1 - R') / 2 * ρ .e +
            (μ - 1) * (-(R' * (ρ .a + ρ .e)) * (ρ .b / cooperatorDensity ρ) +
              ((1 - R') * (ρ .c + ρ .e / 2)) * (ρ .e / (2 * defectorDensity ρ))) := by ring
      _ = _ := by rw [h1]; ring
  · simp only [ebsRateRHS_c]
    calc -ρ .c + (μ - 1) * (R' / (2 * cooperatorDensity ρ) * (ρ .a + ρ .e) * ρ .f -
          (1 - R') / defectorDensity ρ * (ρ .c + ρ .e / 2) * ρ .c)
        = -ρ .c + (μ - 1) * (R' * (ρ .a + ρ .e) * (ρ .f / (2 * cooperatorDensity ρ)) -
            ((1 - R') * (ρ .c + ρ .e / 2)) * (ρ .c / defectorDensity ρ)) := by ring
      _ = _ := by rw [h1]; ring
  · simp only [ebsRateRHS_d]
    calc R' * ρ .c + R' * ρ .e +
          (μ - 1) * (R' / (2 * cooperatorDensity ρ) * (ρ .a + ρ .e) * ρ .e -
            (1 - R') / defectorDensity ρ * (ρ .c + ρ .e / 2) * ρ .d)
        = R' * ρ .c + R' * ρ .e +
            (μ - 1) * (R' * (ρ .a + ρ .e) * (ρ .e / (2 * cooperatorDensity ρ)) -
              ((1 - R') * (ρ .c + ρ .e / 2)) * (ρ .d / defectorDensity ρ)) := by ring
      _ = _ := by rw [h1]; ring
  · simp only [ebsRateRHS_e]
    calc -ρ .e + (μ - 1) * (R' / cooperatorDensity ρ * (ρ .a + ρ .e) * (ρ .b - ρ .e / 2) +
          (1 - R') / defectorDensity ρ * (ρ .c + ρ .e / 2) * (ρ .d - ρ .e / 2))
        = -ρ .e + (μ - 1) * (R' * (ρ .a + ρ .e) * ((ρ .b - ρ .e / 2) / cooperatorDensity ρ) +
            ((1 - R') * (ρ .c + ρ .e / 2)) * ((ρ .d - ρ .e / 2) / defectorDensity ρ)) := by ring
      _ = _ := by rw [h1]; ring
  · simp only [ebsRateRHS_f]
    calc R' * ρ .a + (1 - R') * (ρ .c + ρ .e / 2) +
          (μ - 1) * (R' / cooperatorDensity ρ * (ρ .a + ρ .e) * (ρ .a - ρ .f / 2) +
            (1 - R') / defectorDensity ρ * (ρ .c + ρ .e / 2) * (ρ .c - ρ .f / 2))
        = R' * ρ .a + (1 - R') * (ρ .c + ρ .e / 2) +
            (μ - 1) * (R' * (ρ .a + ρ .e) * ((ρ .a - ρ .f / 2) / cooperatorDensity ρ) +
              ((1 - R') * (ρ .c + ρ .e / 2)) * ((ρ .c - ρ .f / 2) / defectorDensity ρ)) := by ring
      _ = _ := by rw [h1]; ring

/-- Equivalence between steady states of `ebsRateRHS` on the total-density-1 affine hyperplane
and the 8-equation stationary system `ebsStationarySystem`. -/
theorem ebsRateRHS_eq_zero_iff_stationarySystem (μ R' : ℝ) {ρ : PairType → ℝ}
    (hsum : ∑ i : PairType, ρ i = 1) (hμ : μ ≠ 0)
    (hx : cooperatorDensity ρ ≠ 0) (hφ : defectorDensity ρ ≠ 0) :
    (∀ i : PairType, ebsRateRHS μ R' ρ i = 0) ↔ ebsStationarySystem μ R' ρ := by
  rw [ebsStationarySystem_def]
  constructor
  · intro hRHS
    have hderiv : ebsRateRHS μ R' ρ .a + ebsRateRHS μ R' ρ .b +
        (ebsRateRHS μ R' ρ .e + ebsRateRHS μ R' ρ .f) / 2 = 0 := by
      simp [hRHS]
    have hbal : ebsNegBalance R' ρ := (ebs_cooperatorDeriv_eq_zero_iff μ R' hμ hx hφ).mp hderiv
    have h7 : μ * (-(R' / 2) * (ρ .a + ρ .e) + ((1 - R') / 2) * (ρ .c + ρ .e / 2)) = 0 := by
      rw [← ebs_cooperatorDensity_deriv μ R' hx hφ]; exact hderiv
    have h8 : -1 + ρ .a + ρ .b + ρ .c + ρ .d + ρ .e + ρ .f = 0 := by
      simp only [sum_pairType] at hsum; linarith
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h7, h8⟩
    · exact (ebsRateRHS_eq_of_negBalance μ R' hbal .a).symm.trans (hRHS .a)
    · exact (ebsRateRHS_eq_of_negBalance μ R' hbal .b).symm.trans (hRHS .b)
    · exact (ebsRateRHS_eq_of_negBalance μ R' hbal .c).symm.trans (hRHS .c)
    · exact (ebsRateRHS_eq_of_negBalance μ R' hbal .d).symm.trans (hRHS .d)
    · exact (ebsRateRHS_eq_of_negBalance μ R' hbal .e).symm.trans (hRHS .e)
    · exact (ebsRateRHS_eq_of_negBalance μ R' hbal .f).symm.trans (hRHS .f)
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, _⟩ i
    have hbal : ebsNegBalance R' ρ := by
      rw [mul_eq_zero, or_iff_right hμ] at h7
      rw [ebsNegBalance_def]; linarith
    rw [ebsRateRHS_eq_of_negBalance μ R' hbal i]
    cases i
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6

/-! ### 2. Exact Closed-Form EBS Polynomials, Densities, and Quadratic Identity -/

/-- Closed-form polynomial `g_0(R', μ)` (`\label{g_i}`, lines 944--945 with `q = μ - 1` and
the unprimed `R` typo read as `R'`). -/
def ebsAnalyticG0 (R' μ : ℝ) : ℝ :=
  let q := μ - 1;
  R' + 3 * q * R' - 7 * R' ^ 2 - 8 * q * R' ^ 2 + 13 * R' ^ 3 + q * R' ^ 3 -
    4 * R' ^ 4 + 8 * q * R' ^ 4 - 4 * q * R' ^ 5

/-- Definitional unfolding of `ebsAnalyticG0`. -/
theorem ebsAnalyticG0_def (R' μ : ℝ) :
    ebsAnalyticG0 R' μ =
      let q := μ - 1;
      R' + 3 * q * R' - 7 * R' ^ 2 - 8 * q * R' ^ 2 + 13 * R' ^ 3 + q * R' ^ 3 -
        4 * R' ^ 4 + 8 * q * R' ^ 4 - 4 * q * R' ^ 5 := by rfl

/-- Closed-form discriminant polynomial `g_1(R', μ)` (`\label{g_i}`, lines 947--949). -/
def ebsAnalyticG1 (R' μ : ℝ) : ℝ :=
  let q := μ - 1;
  2 - 22 * R' + 97 * R' ^ 2 - 9 * q ^ 2 * R' ^ 2 - 214 * R' ^ 3 + 84 * q ^ 2 * R' ^ 3 +
    235 * R' ^ 4 - 280 * q ^ 2 * R' ^ 4 - 98 * R' ^ 5 + 398 * q ^ 2 * R' ^ 5 -
    17 * R' ^ 6 - 131 * q ^ 2 * R' ^ 6 + 22 * R' ^ 7 - 298 * q ^ 2 * R' ^ 7 -
    4 * R' ^ 8 + 388 * q ^ 2 * R' ^ 8 - 184 * q ^ 2 * R' ^ 9 + 32 * q ^ 2 * R' ^ 10

/-- Definitional unfolding of `ebsAnalyticG1`. -/
theorem ebsAnalyticG1_def (R' μ : ℝ) :
    ebsAnalyticG1 R' μ =
      let q := μ - 1;
      2 - 22 * R' + 97 * R' ^ 2 - 9 * q ^ 2 * R' ^ 2 - 214 * R' ^ 3 + 84 * q ^ 2 * R' ^ 3 +
        235 * R' ^ 4 - 280 * q ^ 2 * R' ^ 4 - 98 * R' ^ 5 + 398 * q ^ 2 * R' ^ 5 -
        17 * R' ^ 6 - 131 * q ^ 2 * R' ^ 6 + 22 * R' ^ 7 - 298 * q ^ 2 * R' ^ 7 -
        4 * R' ^ 8 + 388 * q ^ 2 * R' ^ 8 - 184 * q ^ 2 * R' ^ 9 + 32 * q ^ 2 * R' ^ 10 := by rfl

/-- Closed-form leading polynomial `g_2(R', μ)` (`\label{g_i}`, lines 951--952). -/
def ebsAnalyticG2 (R' μ : ℝ) : ℝ :=
  let q := μ - 1;
  -2 + 14 * R' + 6 * q * R' - 36 * R' ^ 2 - 28 * q * R' ^ 2 + 38 * R' ^ 3 +
    40 * q * R' ^ 3 - 10 * R' ^ 4 - 22 * q * R' ^ 4 + 4 * q * R' ^ 5

/-- Definitional unfolding of `ebsAnalyticG2`. -/
theorem ebsAnalyticG2_def (R' μ : ℝ) :
    ebsAnalyticG2 R' μ =
      let q := μ - 1;
      -2 + 14 * R' + 6 * q * R' - 36 * R' ^ 2 - 28 * q * R' ^ 2 + 38 * R' ^ 3 +
        40 * q * R' ^ 3 - 10 * R' ^ 4 - 22 * q * R' ^ 4 + 4 * q * R' ^ 5 := by rfl

/-- Exact factorization of `ebsAnalyticG2` extracting `R' ^ 2 - 3 * R' + 1`. -/
theorem ebsAnalyticG2_factor (R' μ : ℝ) :
    ebsAnalyticG2 R' μ =
      let q := μ - 1;
      2 * (R' ^ 2 - 3 * R' + 1) *
        (2 * R' ^ 3 * q - 5 * R' ^ 2 * q - 5 * R' ^ 2 + 3 * R' * q + 4 * R' - 1) := by
  rw [ebsAnalyticG2_def]; ring

/-- Exact closed-form analytical cooperator density `x(R', μ)` (`\label{x_R_mu}`, line 939). -/
def ebsAnalyticX (R' μ : ℝ) : ℝ :=
  (ebsAnalyticG0 R' μ - Real.sqrt (ebsAnalyticG1 R' μ)) / ebsAnalyticG2 R' μ

/-- Definitional unfolding of `ebsAnalyticX`. -/
theorem ebsAnalyticX_def (R' μ : ℝ) :
    ebsAnalyticX R' μ =
      (ebsAnalyticG0 R' μ - Real.sqrt (ebsAnalyticG1 R' μ)) / ebsAnalyticG2 R' μ := by rfl

/-- Shared denominator polynomial `ebsAnalyticDen R' x` of the closed-form pair-connection
densities `ebsAnalyticRho`. -/
def ebsAnalyticDen (R' x : ℝ) : ℝ :=
  (R' ^ 2 - 3 * R' + 1) * (10 * R' ^ 2 * x ^ 2 - 8 * R' ^ 2 * x + 2 * R' ^ 2 -
    8 * R' * x ^ 2 + 2 * R' * x + R' + 2 * x ^ 2 - 1)

/-- Definitional unfolding of `ebsAnalyticDen`. -/
theorem ebsAnalyticDen_def (R' x : ℝ) :
    ebsAnalyticDen R' x =
      (R' ^ 2 - 3 * R' + 1) * (10 * R' ^ 2 * x ^ 2 - 8 * R' ^ 2 * x + 2 * R' ^ 2 -
        8 * R' * x ^ 2 + 2 * R' * x + R' + 2 * x ^ 2 - 1) := by rfl

/-- Quadratic residual polynomial in `x` obtained after dividing `(g_2 * x - g_0)^2 - g_1` by
`g_2(R', μ)`. -/
def ebsQuadResidual (R' μ x : ℝ) : ℝ :=
  let q := μ - 1
  ebsAnalyticG2 R' μ * x ^ 2 - 2 * ebsAnalyticG0 R' μ * x +
    (-4 * R' ^ 5 * q + 8 * R' ^ 4 * q - 2 * R' ^ 4 + R' ^ 3 * q + 5 * R' ^ 3 -
      8 * R' ^ 2 * q + 2 * R' ^ 2 + 3 * R' * q - 4 * R' + 1)

/-- Definitional unfolding of `ebsQuadResidual`. -/
theorem ebsQuadResidual_def (R' μ x : ℝ) :
    ebsQuadResidual R' μ x =
      let q := μ - 1
      ebsAnalyticG2 R' μ * x ^ 2 - 2 * ebsAnalyticG0 R' μ * x +
        (-4 * R' ^ 5 * q + 8 * R' ^ 4 * q - 2 * R' ^ 4 + R' ^ 3 * q + 5 * R' ^ 3 -
          8 * R' ^ 2 * q + 2 * R' ^ 2 + 3 * R' * q - 4 * R' + 1) := by rfl

private theorem ebsAnalyticG0_sq_sub_G1 (R' μ : ℝ) :
    let q := μ - 1
    ebsAnalyticG0 R' μ ^ 2 - ebsAnalyticG1 R' μ =
      ebsAnalyticG2 R' μ * (-4 * R' ^ 5 * q + 8 * R' ^ 4 * q - 2 * R' ^ 4 + R' ^ 3 * q +
        5 * R' ^ 3 - 8 * R' ^ 2 * q + 2 * R' ^ 2 + 3 * R' * q - 4 * R' + 1) := by
  rw [ebsAnalyticG0_def, ebsAnalyticG1_def, ebsAnalyticG2_def]; ring

/-- Exact quadratic factorization `(g_2 * x - g_0)^2 - g_1 = g_2 * ebsQuadResidual`. -/
theorem ebs_quadratic_identity (R' μ x : ℝ) :
    (ebsAnalyticG2 R' μ * x - ebsAnalyticG0 R' μ) ^ 2 - ebsAnalyticG1 R' μ =
      ebsAnalyticG2 R' μ * ebsQuadResidual R' μ x := by
  rw [ebsQuadResidual_def]
  have h := ebsAnalyticG0_sq_sub_G1 R' μ
  dsimp only at h ⊢
  linear_combination h

/-- Closed-form analytical steady-state pair-connection densities `(ρ_a, ..., ρ_f)` in terms
of `(R', x)`. -/
def ebsAnalyticRho (R' x : ℝ) : PairType → ℝ
  | .a => -x * (R' + 1) * (2 * R' - 1) * (x - 1) *
      (6 * R' ^ 2 * x - 2 * R' ^ 2 - 4 * R' * x - R' + 1) / ebsAnalyticDen R' x
  | .b => -x * (6 * R' ^ 4 * x ^ 2 - 16 * R' ^ 4 * x + 6 * R' ^ 4 + 8 * R' ^ 3 * x ^ 2 +
      16 * R' ^ 3 * x - 7 * R' ^ 3 - 26 * R' ^ 2 * x ^ 2 + 10 * R' ^ 2 * x - 4 * R' ^ 2 +
      18 * R' * x ^ 2 - 17 * R' * x + 7 * R' - 4 * x ^ 2 + 5 * x - 2) / ebsAnalyticDen R' x
  | .c => -x * (R' - 1) * (4 * R' - 1) * (x - 1) *
      (6 * R' ^ 2 * x - 2 * R' ^ 2 - 4 * R' * x - R' + 1) / ebsAnalyticDen R' x
  | .d => -(x - 1) * (14 * R' ^ 4 * x ^ 2 - 12 * R' ^ 4 * x + 2 * R' ^ 4 - 24 * R' ^ 3 * x ^ 2 +
      28 * R' ^ 3 * x - 5 * R' ^ 3 + 10 * R' ^ 2 * x ^ 2 - 12 * R' ^ 2 * x - 2 * R' ^ 2 -
      2 * R' * x ^ 2 - R' * x + 4 * R' + x - 1) / ebsAnalyticDen R' x
  | .e => 2 * x * (x - 1) * (2 * R' ^ 2 - 2 * R' + 1) *
      (6 * R' ^ 2 * x - 2 * R' ^ 2 - 4 * R' * x - R' + 1) / ebsAnalyticDen R' x
  | .f => 2 * x * (R' - 1) * (R' + 1) * (2 * R' - 1) * (4 * R' - 1) *
      (x - 1) * (2 * x - 1) / ebsAnalyticDen R' x

/-- Componentwise `a` formula for `ebsAnalyticRho`. -/
@[simp] theorem ebsAnalyticRho_a (R' x : ℝ) :
    ebsAnalyticRho R' x .a = -x * (R' + 1) * (2 * R' - 1) * (x - 1) *
      (6 * R' ^ 2 * x - 2 * R' ^ 2 - 4 * R' * x - R' + 1) / ebsAnalyticDen R' x := by rfl

/-- Componentwise `b` formula for `ebsAnalyticRho`. -/
@[simp] theorem ebsAnalyticRho_b (R' x : ℝ) :
    ebsAnalyticRho R' x .b = -x * (6 * R' ^ 4 * x ^ 2 - 16 * R' ^ 4 * x + 6 * R' ^ 4 +
      8 * R' ^ 3 * x ^ 2 + 16 * R' ^ 3 * x - 7 * R' ^ 3 - 26 * R' ^ 2 * x ^ 2 +
      10 * R' ^ 2 * x - 4 * R' ^ 2 + 18 * R' * x ^ 2 - 17 * R' * x + 7 * R' -
      4 * x ^ 2 + 5 * x - 2) / ebsAnalyticDen R' x := by rfl

/-- Componentwise `c` formula for `ebsAnalyticRho`. -/
@[simp] theorem ebsAnalyticRho_c (R' x : ℝ) :
    ebsAnalyticRho R' x .c = -x * (R' - 1) * (4 * R' - 1) * (x - 1) *
      (6 * R' ^ 2 * x - 2 * R' ^ 2 - 4 * R' * x - R' + 1) / ebsAnalyticDen R' x := by rfl

/-- Componentwise `d` formula for `ebsAnalyticRho`. -/
@[simp] theorem ebsAnalyticRho_d (R' x : ℝ) :
    ebsAnalyticRho R' x .d = -(x - 1) * (14 * R' ^ 4 * x ^ 2 - 12 * R' ^ 4 * x + 2 * R' ^ 4 -
      24 * R' ^ 3 * x ^ 2 + 28 * R' ^ 3 * x - 5 * R' ^ 3 + 10 * R' ^ 2 * x ^ 2 -
      12 * R' ^ 2 * x - 2 * R' ^ 2 - 2 * R' * x ^ 2 - R' * x + 4 * R' + x - 1) /
      ebsAnalyticDen R' x := by rfl

/-- Componentwise `e` formula for `ebsAnalyticRho`. -/
@[simp] theorem ebsAnalyticRho_e (R' x : ℝ) :
    ebsAnalyticRho R' x .e = 2 * x * (x - 1) * (2 * R' ^ 2 - 2 * R' + 1) *
      (6 * R' ^ 2 * x - 2 * R' ^ 2 - 4 * R' * x - R' + 1) / ebsAnalyticDen R' x := by rfl

/-- Componentwise `f` formula for `ebsAnalyticRho`. -/
@[simp] theorem ebsAnalyticRho_f (R' x : ℝ) :
    ebsAnalyticRho R' x .f = 2 * x * (R' - 1) * (R' + 1) * (2 * R' - 1) * (4 * R' - 1) *
      (x - 1) * (2 * x - 1) / ebsAnalyticDen R' x := by rfl

/-- Definitional unfolding of `ebsAnalyticRho` at a given `PairType`. -/
theorem ebsAnalyticRho_def (R' x : ℝ) (i : PairType) :
    ebsAnalyticRho R' x i = match i with
      | .a => -x * (R' + 1) * (2 * R' - 1) * (x - 1) *
          (6 * R' ^ 2 * x - 2 * R' ^ 2 - 4 * R' * x - R' + 1) / ebsAnalyticDen R' x
      | .b => -x * (6 * R' ^ 4 * x ^ 2 - 16 * R' ^ 4 * x + 6 * R' ^ 4 + 8 * R' ^ 3 * x ^ 2 +
          16 * R' ^ 3 * x - 7 * R' ^ 3 - 26 * R' ^ 2 * x ^ 2 + 10 * R' ^ 2 * x - 4 * R' ^ 2 +
          18 * R' * x ^ 2 - 17 * R' * x + 7 * R' - 4 * x ^ 2 + 5 * x - 2) / ebsAnalyticDen R' x
      | .c => -x * (R' - 1) * (4 * R' - 1) * (x - 1) *
          (6 * R' ^ 2 * x - 2 * R' ^ 2 - 4 * R' * x - R' + 1) / ebsAnalyticDen R' x
      | .d => -(x - 1) * (14 * R' ^ 4 * x ^ 2 - 12 * R' ^ 4 * x + 2 * R' ^ 4 -
          24 * R' ^ 3 * x ^ 2 + 28 * R' ^ 3 * x - 5 * R' ^ 3 + 10 * R' ^ 2 * x ^ 2 -
          12 * R' ^ 2 * x - 2 * R' ^ 2 - 2 * R' * x ^ 2 - R' * x + 4 * R' + x - 1) /
          ebsAnalyticDen R' x
      | .e => 2 * x * (x - 1) * (2 * R' ^ 2 - 2 * R' + 1) *
          (6 * R' ^ 2 * x - 2 * R' ^ 2 - 4 * R' * x - R' + 1) / ebsAnalyticDen R' x
      | .f => 2 * x * (R' - 1) * (R' + 1) * (2 * R' - 1) * (4 * R' - 1) *
          (x - 1) * (2 * x - 1) / ebsAnalyticDen R' x := by
  cases i <;> rfl

private def ebsNumS (R' x : ℝ) : ℝ :=
  6 * R' ^ 2 * x - 2 * R' ^ 2 - 4 * R' * x - R' + 1

private def ebsDenS (R' x : ℝ) : ℝ :=
  2 * R' ^ 2 * x ^ 2 + 4 * R' ^ 2 * x - 2 * R' ^ 2 - 6 * R' * x ^ 2 +
    2 * R' * x - R' + 2 * x ^ 2 - 2 * x + 1

private def ebsNum (R' x : ℝ) : PairType → ℝ
  | .a => -x * (R' + 1) * (2 * R' - 1) * (x - 1) * ebsNumS R' x
  | .b => -x * (6 * R' ^ 4 * x ^ 2 - 16 * R' ^ 4 * x + 6 * R' ^ 4 + 8 * R' ^ 3 * x ^ 2 +
      16 * R' ^ 3 * x - 7 * R' ^ 3 - 26 * R' ^ 2 * x ^ 2 + 10 * R' ^ 2 * x - 4 * R' ^ 2 +
      18 * R' * x ^ 2 - 17 * R' * x + 7 * R' - 4 * x ^ 2 + 5 * x - 2)
  | .c => -x * (R' - 1) * (4 * R' - 1) * (x - 1) * ebsNumS R' x
  | .d => -(x - 1) * (14 * R' ^ 4 * x ^ 2 - 12 * R' ^ 4 * x + 2 * R' ^ 4 - 24 * R' ^ 3 * x ^ 2 +
      28 * R' ^ 3 * x - 5 * R' ^ 3 + 10 * R' ^ 2 * x ^ 2 - 12 * R' ^ 2 * x - 2 * R' ^ 2 -
      2 * R' * x ^ 2 - R' * x + 4 * R' + x - 1)
  | .e => 2 * x * (x - 1) * (2 * R' ^ 2 - 2 * R' + 1) * ebsNumS R' x
  | .f => 2 * x * (R' - 1) * (R' + 1) * (2 * R' - 1) * (4 * R' - 1) * (x - 1) * (2 * x - 1)

private theorem ebsAnalyticRho_eq_div (R' x : ℝ) (i : PairType) :
    ebsAnalyticRho R' x i = ebsNum R' x i / ebsAnalyticDen R' x := by
  cases i <;> rfl

private theorem ebsNum_sum (R' x : ℝ) :
    ∑ i : PairType, ebsNum R' x i = ebsAnalyticDen R' x := by
  simp only [sum_pairType, ebsNum, ebsNumS, ebsAnalyticDen_def]; ring

private theorem cooperatorDensity_ebsNum (R' x : ℝ) :
    ebsNum R' x .a + ebsNum R' x .b + (ebsNum R' x .e + ebsNum R' x .f) / 2 =
      x * ebsAnalyticDen R' x := by
  simp only [ebsNum, ebsNumS, ebsAnalyticDen_def]; ring

private theorem defectorDensity_ebsNum (R' x : ℝ) :
    ebsNum R' x .c + ebsNum R' x .d + (ebsNum R' x .e + ebsNum R' x .f) / 2 =
      (1 - x) * ebsAnalyticDen R' x := by
  simp only [ebsNum, ebsNumS, ebsAnalyticDen_def]; ring

private theorem ebsNum_negBalance (R' x : ℝ) :
    (1 - R') * (ebsNum R' x .c + ebsNum R' x .e / 2) =
      R' * (ebsNum R' x .a + ebsNum R' x .e) := by
  simp only [ebsNum, ebsNumS]; ring

private theorem ebsNum_ae (R' x : ℝ) :
    ebsNum R' x .a + ebsNum R' x .e =
      x * (R' - 1) * (2 * R' - 3) * (x - 1) * ebsNumS R' x := by
  simp only [ebsNum, ebsNumS]; ring

private theorem ebsQuadResidual_eq_denS (R' μ x : ℝ) :
    ebsQuadResidual R' μ x =
      (μ - 1) * R' * (R' - 1) * (2 * R' - 3) * ebsDenS R' x - ebsAnalyticDen R' x := by
  rw [ebsQuadResidual_def, ebsAnalyticG2_def, ebsAnalyticG0_def, ebsAnalyticDen_def, ebsDenS]
  ring

/-- The closed-form analytical densities sum to `1` whenever `ebsAnalyticDen R' x ≠ 0`. -/
theorem ebsAnalyticRho_sum (R' x : ℝ) (hden : ebsAnalyticDen R' x ≠ 0) :
    ∑ i : PairType, ebsAnalyticRho R' x i = 1 := by
  simp only [ebsAnalyticRho_eq_div, ← Finset.sum_div, ebsNum_sum]
  exact div_self hden

/-- The cooperator density of `ebsAnalyticRho R' x` equals `x` whenever
`ebsAnalyticDen R' x ≠ 0`. -/
theorem cooperatorDensity_ebsAnalyticRho (R' x : ℝ) (hden : ebsAnalyticDen R' x ≠ 0) :
    cooperatorDensity (ebsAnalyticRho R' x) = x := by
  rw [cooperatorDensity_def]
  simp only [ebsAnalyticRho_eq_div]
  have h := cooperatorDensity_ebsNum R' x
  calc ebsNum R' x .a / ebsAnalyticDen R' x + ebsNum R' x .b / ebsAnalyticDen R' x +
        (ebsNum R' x .e / ebsAnalyticDen R' x + ebsNum R' x .f / ebsAnalyticDen R' x) / 2
      = (ebsNum R' x .a + ebsNum R' x .b + (ebsNum R' x .e + ebsNum R' x .f) / 2) /
          ebsAnalyticDen R' x := by ring
    _ = (x * ebsAnalyticDen R' x) / ebsAnalyticDen R' x := by rw [h]
    _ = x := mul_div_cancel_right₀ x hden

/-- The defector density of `ebsAnalyticRho R' x` equals `1 - x` whenever
`ebsAnalyticDen R' x ≠ 0`. -/
theorem defectorDensity_ebsAnalyticRho (R' x : ℝ) (hden : ebsAnalyticDen R' x ≠ 0) :
    defectorDensity (ebsAnalyticRho R' x) = 1 - x := by
  rw [defectorDensity_def]
  simp only [ebsAnalyticRho_eq_div]
  have h := defectorDensity_ebsNum R' x
  calc ebsNum R' x .c / ebsAnalyticDen R' x + ebsNum R' x .d / ebsAnalyticDen R' x +
        (ebsNum R' x .e / ebsAnalyticDen R' x + ebsNum R' x .f / ebsAnalyticDen R' x) / 2
      = (ebsNum R' x .c + ebsNum R' x .d + (ebsNum R' x .e + ebsNum R' x .f) / 2) /
          ebsAnalyticDen R' x := by ring
    _ = ((1 - x) * ebsAnalyticDen R' x) / ebsAnalyticDen R' x := by rw [h]
    _ = 1 - x := mul_div_cancel_right₀ (1 - x) hden

/-- The closed-form densities `ebsAnalyticRho R' x` satisfy `ebsNegBalance` whenever
`ebsAnalyticDen R' x ≠ 0`. -/
theorem ebsNegBalance_ebsAnalyticRho (R' x : ℝ) (hden : ebsAnalyticDen R' x ≠ 0) :
    ebsNegBalance R' (ebsAnalyticRho R' x) := by
  rw [ebsNegBalance_def]
  simp only [ebsAnalyticRho_eq_div]
  have h := ebsNum_negBalance R' x
  field_simp [hden]
  linarith only [h]

/-! ### 3. Forward Sufficiency and Backward Necessity -/

/-- **Forward Sufficiency**: whenever `ebsAnalyticG1 R' μ ≥ 0`,
`ebsAnalyticG2 R' μ ≠ 0`, `x = ebsAnalyticX R' μ` avoids `0, 1`, and `ebsAnalyticDen R' x ≠ 0`,
`ebsAnalyticRho R' x` is an exact steady state of `ebsRateRHS μ R'`. -/
theorem ebsRateRHS_ebsAnalyticX_eq_zero {R' μ x : ℝ}
    (hg1 : 0 ≤ ebsAnalyticG1 R' μ) (hg2 : ebsAnalyticG2 R' μ ≠ 0)
    (hx_eq : x = ebsAnalyticX R' μ) (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (hden : ebsAnalyticDen R' x ≠ 0) :
    ∀ i : PairType, ebsRateRHS μ R' (ebsAnalyticRho R' x) i = 0 := by
  have hsqrt : ebsAnalyticG2 R' μ * x - ebsAnalyticG0 R' μ = -Real.sqrt (ebsAnalyticG1 R' μ) := by
    rw [hx_eq, ebsAnalyticX_def, mul_div_cancel₀ _ hg2]; ring
  have hquad0 : ebsQuadResidual R' μ x = 0 := by
    have hsq : (ebsAnalyticG2 R' μ * x - ebsAnalyticG0 R' μ) ^ 2 - ebsAnalyticG1 R' μ = 0 := by
      rw [hsqrt, neg_sq, Real.sq_sqrt hg1, sub_self]
    rw [ebs_quadratic_identity] at hsq
    exact (mul_eq_zero.mp hsq).resolve_left hg2
  have hK : (μ - 1) * R' * (R' - 1) * (2 * R' - 3) * ebsDenS R' x = ebsAnalyticDen R' x := by
    have hres := ebsQuadResidual_eq_denS R' μ x
    rw [hquad0] at hres
    linarith
  have hdenS : ebsDenS R' x ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hK; exact hden hK.symm
  have hbal := ebsNegBalance_ebsAnalyticRho R' x hden
  have hco := cooperatorDensity_ebsAnalyticRho R' x hden
  have hdef := defectorDensity_ebsAnalyticRho R' x hden
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have hae : ebsAnalyticRho R' x .a + ebsAnalyticRho R' x .e =
      x * (R' - 1) * (2 * R' - 3) * (x - 1) * ebsNumS R' x / ebsAnalyticDen R' x := by
    simp only [ebsAnalyticRho_eq_div, ← add_div, ebsNum_ae]
  have hs_eq : (μ - 1) * R' * (ebsAnalyticRho R' x .a + ebsAnalyticRho R' x .e) =
      x * (x - 1) * ebsNumS R' x / ebsDenS R' x := by
    rw [hae, mul_div_assoc', div_eq_div_iff hden hdenS]
    linear_combination (x * (x - 1) * ebsNumS R' x) * hK
  intro i
  rw [ebsRateRHS_eq_of_negBalance μ R' hbal i]
  cases i <;> dsimp only <;> rw [hco, hdef, hs_eq] <;>
    simp only [ebsAnalyticRho_eq_div] <;> field_simp [hden, hdenS, hx0, h1x] <;>
    (simp only [ebsNum, ebsNumS, ebsDenS]; ring)

private theorem hom_two_by_two_det_zero {a b c d u v : ℝ}
    (h1 : a * u + b * v = 0) (h2 : c * u + d * v = 0) (huv : u ≠ 0 ∨ v ≠ 0) :
    a * d - b * c = 0 := by
  rcases huv with hu | hv
  · have : (a * d - b * c) * u = d * (a * u + b * v) - b * (c * u + d * v) := by ring
    rw [h1, h2, mul_zero, mul_zero, sub_self] at this
    exact (mul_eq_zero.mp this).resolve_right hu
  · have : (a * d - b * c) * v = a * (c * u + d * v) - c * (a * u + b * v) := by ring
    rw [h1, h2, mul_zero, mul_zero, sub_self] at this
    exact (mul_eq_zero.mp this).resolve_right hv

private def ebsC5e (R' x S : ℝ) : ℝ :=
  x * (R' - 1) * (S + x) * (x - 1) * (-S + x - 1)

private def ebsC5f (R' x S : ℝ) : ℝ :=
  S * (-2 * R' * S * x + R' * S + 2 * R' * x ^ 3 - 3 * R' * x ^ 2 + R' * x +
    S * x ^ 2 - x ^ 3 + x ^ 2)

private def ebsCcee (R' x S : ℝ) : ℝ :=
  -x * (3 * R' - 1) * (S + x) * (x - 1) * (-S + x - 1)

private def ebsCcef (R' x S : ℝ) : ℝ :=
  S * (-2 * R' * S * x ^ 2 + 2 * R' * S * x - R' * S + R' * x ^ 2 - R' * x +
    S * x ^ 2 - 2 * S * x + S + x ^ 3 - 2 * x ^ 2 + x)

private theorem ebsC5_from_eq2_eq4_eq5 {R' x S rb rd re rf : ℝ}
    (h2 : 2 * (1 - x) * S * (S + x) * rb =
      x ^ 2 * S * (1 - R') * rf + x * (S + x) * ((1 - x) * (1 - R') + S) * re)
    (h4 : 2 * x * S * (S + 1 - x) * rd =
      (1 - x) ^ 2 * S * R' * rf + (1 - x) * (S + 1 - x) * (2 * x * R' + S) * re)
    (h5 : -(2 * x * (1 - x) + S) * re + 2 * (1 - x) * S * rb + 2 * x * S * rd = 0) :
    ebsC5e R' x S * re + ebsC5f R' x S * rf = 0 := by
  have h5' : -(2 * x * (1 - x) + S) * (S + x) * (S + 1 - x) * re +
      (S + 1 - x) * (2 * (1 - x) * S * (S + x) * rb) +
      (S + x) * (2 * x * S * (S + 1 - x) * rd) = 0 := by
    linear_combination (S + x) * (S + 1 - x) * h5
  rw [h2, h4] at h5'
  rw [ebsC5e, ebsC5f]
  linear_combination h5'

private theorem ebsCce_from_eq1_eq3_ce {R' x S ra rc re rf : ℝ}
    (h1 : 2 * (1 - x) * (S + x) * ra = S * x * rf)
    (h3 : 2 * x * (S + 1 - x) * rc = S * (1 - x) * rf)
    (hce : (1 - R') * (rc + re / 2) - R' * (ra + re) = 0) :
    ebsCcee R' x S * re + ebsCcef R' x S * rf = 0 := by
  have hce' : (1 - R') * ((S + x) * (1 - x) * (2 * x * (S + 1 - x) * rc) +
        x * (1 - x) * (S + x) * (S + 1 - x) * re) -
      R' * ((S + 1 - x) * x * (2 * (1 - x) * (S + x) * ra) +
        2 * x * (1 - x) * (S + x) * (S + 1 - x) * re) = 0 := by
    linear_combination 2 * x * (1 - x) * (S + x) * (S + 1 - x) * hce
  rw [h1, h3] at hce'
  rw [ebsCcee, ebsCcef]
  linear_combination hce'

private theorem ebsDetA_factor (R' x S : ℝ) :
    ebsC5e R' x S * ebsCcef R' x S - ebsC5f R' x S * ebsCcee R' x S =
      -S * x * (S + x) * (x - 1) * (-S + x - 1) *
        (ebsDenS R' x * S - x * (x - 1) * ebsNumS R' x) := by
  rw [ebsC5e, ebsC5f, ebsCcee, ebsCcef, ebsDenS, ebsNumS]; ring

private theorem ebsDenS_bezout (R' x : ℝ) :
    2 * R' ^ 2 * (3 * R' - 2) ^ 2 * ebsDenS R' x -
      (6 * R' ^ 4 * x + 14 * R' ^ 4 - 22 * R' ^ 3 * x - 7 * R' ^ 3 +
        18 * R' ^ 2 * x - 12 * R' ^ 2 - 4 * R' * x + 8 * R' - 1) * ebsNumS R' x =
      -(R' - 1) * (R' + 1) * (2 * R' - 1) * (4 * R' - 1) * (R' ^ 2 - 3 * R' + 1) := by
  rw [ebsDenS, ebsNumS]; ring

private theorem ebsDenS_add_x_id (R' x S : ℝ) :
    ebsDenS R' x * (S + x) - (ebsDenS R' x * S - x * (x - 1) * ebsNumS R' x) =
      x ^ 2 * (R' - 1) * (4 * R' - 1) * (2 * x - 1) := by
  rw [ebsDenS, ebsNumS]; ring

private theorem ebsDenS_add_one_sub_x_id (R' x S : ℝ) :
    ebsDenS R' x * (S + 1 - x) - (ebsDenS R' x * S - x * (x - 1) * ebsNumS R' x) =
      (R' + 1) * (2 * R' - 1) * (x - 1) ^ 2 * (2 * x - 1) := by
  rw [ebsDenS, ebsNumS]; ring

private theorem ebsC5_subst_S {R' x : ℝ} (h0 : ebsDenS R' x ≠ 0) (re rf : ℝ) :
    let S := x * (x - 1) * ebsNumS R' x / ebsDenS R' x;
    ebsC5e R' x S * re + ebsC5f R' x S * rf =
      -x ^ 3 * (R' - 1) * (x - 1) ^ 3 * (2 * x - 1) *
        ((R' - 1) * (R' + 1) * (2 * R' - 1) * (4 * R' - 1) * (2 * x - 1) * re -
          (2 * R' ^ 2 - 2 * R' + 1) * ebsNumS R' x * rf) / ebsDenS R' x ^ 2 := by
  intro S
  dsimp only [S]
  rw [ebsC5e, ebsC5f]; field_simp [h0]; simp only [ebsDenS, ebsNumS]; ring

private theorem ebsNum_rel_a {R' x : ℝ} (h0 : ebsDenS R' x ≠ 0) :
    let S := x * (x - 1) * ebsNumS R' x / ebsDenS R' x;
    2 * (1 - x) * (S + x) * ebsNum R' x .a = S * x * ebsNum R' x .f := by
  intro S
  dsimp only [S]
  field_simp [h0]; simp only [ebsDenS, ebsNum, ebsNumS]; ring

private theorem ebsNum_rel_c {R' x : ℝ} (h0 : ebsDenS R' x ≠ 0) :
    let S := x * (x - 1) * ebsNumS R' x / ebsDenS R' x;
    2 * x * (S + 1 - x) * ebsNum R' x .c = S * (1 - x) * ebsNum R' x .f := by
  intro S
  dsimp only [S]
  field_simp [h0]; simp only [ebsDenS, ebsNum, ebsNumS]; ring

private theorem ebsNum_rel_b {R' x : ℝ} (h0 : ebsDenS R' x ≠ 0) :
    let S := x * (x - 1) * ebsNumS R' x / ebsDenS R' x;
    2 * (1 - x) * S * (S + x) * ebsNum R' x .b =
      x ^ 2 * S * (1 - R') * ebsNum R' x .f +
        x * (S + x) * ((1 - x) * (1 - R') + S) * ebsNum R' x .e := by
  intro S
  dsimp only [S]
  field_simp [h0]; simp only [ebsDenS, ebsNum, ebsNumS]; ring

private theorem ebsNum_rel_d {R' x : ℝ} (h0 : ebsDenS R' x ≠ 0) :
    let S := x * (x - 1) * ebsNumS R' x / ebsDenS R' x;
    2 * x * S * (S + 1 - x) * ebsNum R' x .d =
      (1 - x) ^ 2 * S * R' * ebsNum R' x .f +
        (1 - x) * (S + 1 - x) * (2 * x * R' + S) * ebsNum R' x .e := by
  intro S
  dsimp only [S]
  field_simp [h0]; simp only [ebsDenS, ebsNum, ebsNumS]; ring

/-- **Backward Necessity (`\label{RE_set_inv}` to `\label{x_R_mu}`)**: every
steady state `ρ` of `ebsRateRHS μ R'` with `0 < R' < 1`, `1 < μ`, `∑ i, ρ i = 1`,
`0 < cooperatorDensity ρ < 1`, `0 < ρ .a + ρ .e`, and `ebsAnalyticDen R' x ≠ 0` necessarily
equals `ebsAnalyticRho R' x` and satisfies `(g_2 * x - g_0)^2 = g_1`. -/
theorem ebsRateRHS_eq_zero_implies_analytic {μ R' : ℝ} {ρ : PairType → ℝ}
    (hR0 : 0 < R') (hR1 : R' < 1) (hμ : 1 < μ)
    (hsum : ∑ i : PairType, ρ i = 1)
    (hx0 : 0 < cooperatorDensity ρ) (hx1 : cooperatorDensity ρ < 1)
    (hae : 0 < ρ .a + ρ .e)
    (hRHS : ∀ i : PairType, ebsRateRHS μ R' ρ i = 0)
    (hden : ebsAnalyticDen R' (cooperatorDensity ρ) ≠ 0) :
    let x := cooperatorDensity ρ
    ρ = ebsAnalyticRho R' x ∧
      (ebsAnalyticG2 R' μ * x - ebsAnalyticG0 R' μ) ^ 2 = ebsAnalyticG1 R' μ := by
  intro x
  have hφ_eq : defectorDensity ρ = 1 - x := by
    have h := cooperatorDensity_add_defectorDensity ρ
    rw [hsum] at h
    linarith
  have hx_ne : x ≠ 0 := hx0.ne'
  have hx1_ne : x - 1 ≠ 0 := sub_ne_zero.mpr hx1.ne
  have h1x_ne : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.ne'
  have hφ_ne : defectorDensity ρ ≠ 0 := by rw [hφ_eq]; exact h1x_ne
  have hμ_ne : μ ≠ 0 := (by linarith : 0 < μ).ne'
  have hR_sub1 : R' - 1 ≠ 0 := sub_ne_zero.mpr hR1.ne
  have hR_add1 : R' + 1 ≠ 0 := (by linarith : 0 < R' + 1).ne'
  have hR_quad : R' ^ 2 - 3 * R' + 1 ≠ 0 := by
    intro h0; apply hden; rw [ebsAnalyticDen_def, h0, zero_mul]
  let S : ℝ := (μ - 1) * R' * (ρ .a + ρ .e)
  have hS_pos : 0 < S := mul_pos (mul_pos (sub_pos.mpr hμ) hR0) hae
  have hS_ne : S ≠ 0 := hS_pos.ne'
  have hSx_ne : S + x ≠ 0 := (add_pos hS_pos hx0).ne'
  have hS1x_ne : S + 1 - x ≠ 0 := (by linarith : 0 < S + 1 - x).ne'
  have hSx1_ne : -S + x - 1 ≠ 0 := fun h ↦ hS1x_ne (by linarith)
  have hstat := (ebsRateRHS_eq_zero_iff_stationarySystem μ R' hsum hμ_ne hx_ne hφ_ne).mp hRHS
  rw [ebsStationarySystem_def] at hstat
  rcases hstat with ⟨heq1, heq2, heq3, heq4, heq5, _, heq7, _⟩
  have hce : (1 - R') * (ρ .c + ρ .e / 2) - R' * (ρ .a + ρ .e) = 0 := by
    rw [mul_eq_zero, or_iff_right hμ_ne] at heq7
    linarith
  have heq1' : -ρ .a + S * (-ρ .a / x + ρ .f / (2 * (1 - x))) = 0 := by
    simpa only [S, hφ_eq] using heq1
  have heq2' : (1 - R') * ρ .a + ((1 - R') / 2) * ρ .e +
      S * (-ρ .b / x + ρ .e / (2 * (1 - x))) = 0 := by
    simpa only [S, hφ_eq] using heq2
  have heq3' : -ρ .c + S * (ρ .f / (2 * x) - ρ .c / (1 - x)) = 0 := by
    simpa only [S, hφ_eq] using heq3
  have heq4' : R' * ρ .c + R' * ρ .e + S * (ρ .e / (2 * x) - ρ .d / (1 - x)) = 0 := by
    simpa only [S, hφ_eq] using heq4
  have heq5' : -ρ .e + S * ((ρ .b - ρ .e / 2) / x + (ρ .d - ρ .e / 2) / (1 - x)) = 0 := by
    simpa only [S, hφ_eq] using heq5
  have h1_poly : 2 * (1 - x) * (S + x) * ρ .a = S * x * ρ .f := by
    have := congrArg (· * (2 * x * (1 - x))) heq1'
    field_simp [hx_ne, h1x_ne] at this; linarith
  have h3_poly : 2 * x * (S + 1 - x) * ρ .c = S * (1 - x) * ρ .f := by
    have := congrArg (· * (2 * x * (1 - x))) heq3'
    field_simp [hx_ne, h1x_ne] at this; linarith
  have h2_poly : 2 * (1 - x) * S * (S + x) * ρ .b =
      x ^ 2 * S * (1 - R') * ρ .f + x * (S + x) * ((1 - x) * (1 - R') + S) * ρ .e := by
    have h2m : 2 * x * (1 - x) * (1 - R') * ρ .a + x * (1 - x) * (1 - R') * ρ .e -
        2 * (1 - x) * S * ρ .b + x * S * ρ .e = 0 := by
      have := congrArg (· * (2 * x * (1 - x))) heq2'
      field_simp [hx_ne, h1x_ne] at this; linarith
    have h2m' := congrArg (· * (S + x)) h2m
    rw [zero_mul] at h2m'
    linear_combination -h2m' + x * (1 - R') * h1_poly
  have h4_poly : 2 * x * S * (S + 1 - x) * ρ .d =
      (1 - x) ^ 2 * S * R' * ρ .f + (1 - x) * (S + 1 - x) * (2 * x * R' + S) * ρ .e := by
    have h4m : 2 * x * (1 - x) * R' * ρ .c + 2 * x * (1 - x) * R' * ρ .e +
        (1 - x) * S * ρ .e - 2 * x * S * ρ .d = 0 := by
      have := congrArg (· * (2 * x * (1 - x))) heq4'
      field_simp [hx_ne, h1x_ne] at this; linarith
    have h4m' := congrArg (· * (S + 1 - x)) h4m
    rw [zero_mul] at h4m'
    linear_combination -h4m' + (1 - x) * R' * h3_poly
  have h5_raw : -(2 * x * (1 - x) + S) * ρ .e + 2 * (1 - x) * S * ρ .b +
      2 * x * S * ρ .d = 0 := by
    have := congrArg (· * (2 * x * (1 - x))) heq5'
    field_simp [hx_ne, h1x_ne] at this; linarith
  have hE5 := ebsC5_from_eq2_eq4_eq5 h2_poly h4_poly h5_raw
  have hEce := ebsCce_from_eq1_eq3_ce h1_poly h3_poly hce
  have hef_nz : ρ .e ≠ 0 ∨ ρ .f ≠ 0 := by
    by_contra h0; push Not at h0
    rw [h0.2, mul_zero] at h1_poly
    have ha0 : ρ .a = 0 := (mul_eq_zero.mp h1_poly).resolve_left (by positivity)
    linarith [h0.1]
  have hdet0 := hom_two_by_two_det_zero hE5 hEce hef_nz
  rw [ebsDetA_factor] at hdet0
  have hS_rel : ebsDenS R' x * S = x * (x - 1) * ebsNumS R' x := by
    have hfac : -S * x * (S + x) * (x - 1) * (-S + x - 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hS_ne) hx_ne) hSx_ne)
        hx1_ne) hSx1_ne
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdet0).resolve_left hfac)
  have hdenS_ne : ebsDenS R' x ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hS_rel
    have hnum0 : ebsNumS R' x = 0 :=
      (mul_eq_zero.mp hS_rel.symm).resolve_left (mul_ne_zero hx_ne hx1_ne)
    have hbez := ebsDenS_bezout R' x
    rw [h0, hnum0, mul_zero, mul_zero, sub_self] at hbez
    have hbez' : (R' - 1) * (R' + 1) * (2 * R' - 1) * (4 * R' - 1) *
        (R' ^ 2 - 3 * R' + 1) = 0 := by linear_combination hbez
    have h24 : (2 * R' - 1) * (4 * R' - 1) = 0 := by
      rcases mul_eq_zero.mp hbez' with h3 | hq
      · rcases mul_eq_zero.mp h3 with h2 | h41
        · rcases mul_eq_zero.mp h2 with h12 | h21
          · exact absurd ((mul_eq_zero.mp h12).resolve_left hR_sub1) hR_add1
          · exact mul_eq_zero_of_left h21 _
        · exact mul_eq_zero_of_right _ h41
      · exact absurd hq hR_quad
    rcases mul_eq_zero.mp h24 with h21 | h41
    · have hR_half : R' = 1 / 2 := by linarith
      rw [ebsNumS, hR_half] at hnum0
      have : x = 0 := by linarith
      exact hx_ne this
    · have hR_quart : R' = 1 / 4 := by linarith
      rw [ebsNumS, hR_quart] at hnum0
      have : x = 1 := by linarith
      exact hx1_ne (sub_eq_zero.mpr this)
  have hnumS_ne : ebsNumS R' x ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hS_rel
    exact ((mul_eq_zero.mp hS_rel).resolve_left hdenS_ne) |> hS_ne
  have h4R_2x : (4 * R' - 1) * (2 * x - 1) ≠ 0 := by
    have h1 := ebsDenS_add_x_id R' x S
    rw [hS_rel, sub_self, sub_zero] at h1
    have hnz : ebsDenS R' x * (S + x) ≠ 0 := mul_ne_zero hdenS_ne hSx_ne
    intro h0; apply hnz; rw [h1]
    calc x ^ 2 * (R' - 1) * (4 * R' - 1) * (2 * x - 1)
        = (x ^ 2 * (R' - 1)) * ((4 * R' - 1) * (2 * x - 1)) := by ring
      _ = 0 := by rw [h0, mul_zero]
  have h4R_ne : 4 * R' - 1 ≠ 0 := left_ne_zero_of_mul h4R_2x
  have h2x_ne : 2 * x - 1 ≠ 0 := right_ne_zero_of_mul h4R_2x
  have h2R_ne : 2 * R' - 1 ≠ 0 := by
    have h1 := ebsDenS_add_one_sub_x_id R' x S
    rw [hS_rel, sub_self, sub_zero] at h1
    have hnz : ebsDenS R' x * (S + 1 - x) ≠ 0 := mul_ne_zero hdenS_ne hS1x_ne
    intro h0; apply hnz; rw [h1, h0]; ring
  have hS_eq : S = x * (x - 1) * ebsNumS R' x / ebsDenS R' x := eq_div_iff hdenS_ne |>.mpr <| by
    rw [mul_comm]; exact hS_rel
  have hE5_s := ebsC5_subst_S hdenS_ne (ρ .e) (ρ .f)
  dsimp only at hE5_s
  rw [← hS_eq, hE5] at hE5_s
  have hK_ne : -x ^ 3 * (R' - 1) * (x - 1) ^ 3 * (2 * x - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 hx_ne)) hR_sub1)
      (pow_ne_zero 3 hx1_ne)) h2x_ne
  have hef_rel : (R' - 1) * (R' + 1) * (2 * R' - 1) * (4 * R' - 1) * (2 * x - 1) * ρ .e =
      (2 * R' ^ 2 - 2 * R' + 1) * ebsNumS R' x * ρ .f := by
    have hdiv0 := (div_eq_zero_iff.mp hE5_s.symm).resolve_right (pow_ne_zero 2 hdenS_ne)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiv0).resolve_left hK_ne)
  have hrf_num_ne : ebsNum R' x .f ≠ 0 := by
    simp only [ebsNum]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero two_ne_zero hx_ne) hR_sub1) hR_add1) h2R_ne) h4R_ne) hx1_ne) h2x_ne
  let t : ℝ := ρ .f / ebsNum R' x .f
  have hrf_t : ρ .f = t * ebsNum R' x .f := (div_mul_cancel₀ _ hrf_num_ne).symm
  have hre_t : ρ .e = t * ebsNum R' x .e := by
    have hfac_ne : (R' - 1) * (R' + 1) * (2 * R' - 1) * (4 * R' - 1) * (2 * x - 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hR_sub1 hR_add1) h2R_ne) h4R_ne) h2x_ne
    apply mul_left_cancel₀ hfac_ne
    rw [hef_rel, hrf_t]
    simp only [ebsNum]; ring
  have hra_t : ρ .a = t * ebsNum R' x .a := by
    have hD1_ne : 2 * (1 - x) * (S + x) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero h1x_ne) hSx_ne
    apply mul_left_cancel₀ hD1_ne
    have hrel := ebsNum_rel_a hdenS_ne
    dsimp only at hrel; rw [← hS_eq] at hrel
    rw [h1_poly, hrf_t]; linear_combination -t * hrel
  have hrc_t : ρ .c = t * ebsNum R' x .c := by
    have hD2_ne : 2 * x * (S + 1 - x) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hx_ne) hS1x_ne
    apply mul_left_cancel₀ hD2_ne
    have hrel := ebsNum_rel_c hdenS_ne
    dsimp only at hrel; rw [← hS_eq] at hrel
    rw [h3_poly, hrf_t]; linear_combination -t * hrel
  have hrb_t : ρ .b = t * ebsNum R' x .b := by
    have hD3_ne : 2 * (1 - x) * S * (S + x) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h1x_ne) hS_ne) hSx_ne
    apply mul_left_cancel₀ hD3_ne
    have hrel := ebsNum_rel_b hdenS_ne
    dsimp only at hrel; rw [← hS_eq] at hrel
    rw [h2_poly, hrf_t, hre_t]
    calc x ^ 2 * S * (1 - R') * (t * ebsNum R' x .f) +
          x * (S + x) * ((1 - x) * (1 - R') + S) * (t * ebsNum R' x .e)
        = t * (x ^ 2 * S * (1 - R') * ebsNum R' x .f +
            x * (S + x) * ((1 - x) * (1 - R') + S) * ebsNum R' x .e) := by ring
      _ = t * (2 * (1 - x) * S * (S + x) * ebsNum R' x .b) := by rw [hrel]
      _ = 2 * (1 - x) * S * (S + x) * (t * ebsNum R' x .b) := by ring
  have hrd_t : ρ .d = t * ebsNum R' x .d := by
    have hD4_ne : 2 * x * S * (S + 1 - x) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hx_ne) hS_ne) hS1x_ne
    apply mul_left_cancel₀ hD4_ne
    have hrel := ebsNum_rel_d hdenS_ne
    dsimp only at hrel; rw [← hS_eq] at hrel
    rw [h4_poly, hrf_t, hre_t]
    calc (1 - x) ^ 2 * S * R' * (t * ebsNum R' x .f) +
          (1 - x) * (S + 1 - x) * (2 * x * R' + S) * (t * ebsNum R' x .e)
        = t * ((1 - x) ^ 2 * S * R' * ebsNum R' x .f +
            (1 - x) * (S + 1 - x) * (2 * x * R' + S) * ebsNum R' x .e) := by ring
      _ = t * (2 * x * S * (S + 1 - x) * ebsNum R' x .d) := by rw [hrel]
      _ = 2 * x * S * (S + 1 - x) * (t * ebsNum R' x .d) := by ring
  have ht_den : t = (ebsAnalyticDen R' x)⁻¹ := by
    have hco_eq : x = t * (x * ebsAnalyticDen R' x) := by
      have hx_def : x = ρ .a + ρ .b + (ρ .e + ρ .f) / 2 := cooperatorDensity_def ρ
      rw [hra_t, hrb_t, hre_t, hrf_t] at hx_def
      rw [← cooperatorDensity_ebsNum R' x]
      linarith only [hx_def]
    have htd1 : t * ebsAnalyticDen R' x = 1 := by
      apply mul_left_cancel₀ hx_ne
      linarith only [hco_eq]
    exact eq_inv_of_mul_eq_one_left htd1
  have hrho_eq : ρ = ebsAnalyticRho R' x := by
    ext i
    rw [ebsAnalyticRho_eq_div, div_eq_mul_inv, mul_comm, ← ht_den]
    cases i
    · exact hra_t
    · exact hrb_t
    · exact hrc_t
    · exact hrd_t
    · exact hre_t
    · exact hrf_t
  refine ⟨hrho_eq, ?_⟩
  have hS_val : S = (μ - 1) * R' * (ebsNum R' x .a + ebsNum R' x .e) / ebsAnalyticDen R' x := by
    dsimp only [S]
    rw [hra_t, hre_t, ht_den]; ring
  have hquad0 : ebsQuadResidual R' μ x = 0 := by
    rw [ebsQuadResidual_eq_denS]
    have hres : x * (x - 1) * ebsNumS R' x *
        ((μ - 1) * R' * (R' - 1) * (2 * R' - 3) * ebsDenS R' x - ebsAnalyticDen R' x) = 0 := by
      have h1 : ebsDenS R' x * S = x * (x - 1) * ebsNumS R' x := hS_rel
      rw [hS_val] at h1
      have h2 := congrArg (· * ebsAnalyticDen R' x) h1
      rw [mul_div_assoc', div_mul_cancel₀ _ hden, ebsNum_ae] at h2
      linear_combination h2
    exact (mul_eq_zero.mp hres).resolve_left (mul_ne_zero (mul_ne_zero hx_ne hx1_ne) hnumS_ne)
  have hqid := ebs_quadratic_identity R' μ x
  rw [hquad0, mul_zero] at hqid
  linarith only [hqid]

/-! ### 4. Coupled Steady-State Equation and Active Rational Witness -/

/-- Coupled resource-social steady-state equation (`\label{R_mu_e_CD}`, line 958) obtained by
substituting the closed-form cooperator density `ebsAnalyticX R' μ` into `coupledResourceSteady`. -/
def ebsCoupledSteady (eC eD R' μ : ℝ) : Prop :=
  coupledResourceSteady eC eD R' (ebsAnalyticX R' μ)

/-- Definitional unfolding of `ebsCoupledSteady`. -/
theorem ebsCoupledSteady_def (eC eD R' μ : ℝ) :
    ebsCoupledSteady eC eD R' μ ↔ coupledResourceSteady eC eD R' (ebsAnalyticX R' μ) := by rfl

/-- Exact evaluation of `ebsAnalyticX (1 / 3) (155 / 14) = 3 / 5`. -/
theorem ebsAnalyticX_witness : ebsAnalyticX (1 / 3) (155 / 14) = 3 / 5 := by
  rw [ebsAnalyticX_def]
  have hg0 : ebsAnalyticG0 (1 / 3) (155 / 14) = 187 / 81 := by
    rw [ebsAnalyticG0_def]; norm_num
  have hg1 : ebsAnalyticG1 (1 / 3) (155 / 14) = (133 / 81 : ℝ) ^ 2 := by
    rw [ebsAnalyticG1_def]; norm_num
  have hg2 : ebsAnalyticG2 (1 / 3) (155 / 14) = 10 / 9 := by
    rw [ebsAnalyticG2_def]; norm_num
  rw [hg0, hg1, hg2, Real.sqrt_sq (by norm_num)]
  norm_num

/-- **Non-degenerate all-positive rational active & coupled EBS witness** at `R' = 1 / 3`,
`μ = 155 / 14`, `eC = 1 / 2`, `eD = 4 / 3`: valid resource parameters, `x = 3 / 5`, all six
pair-connection densities strictly positive, simplex membership, exact `ebsRateRHS = 0`, and
coupled resource steady state `ebsCoupledSteady`. -/
theorem ebsAnalytic_active_coupled_witness :
    let R' : ℝ := 1 / 3
    let μ : ℝ := 155 / 14
    let eC : ℝ := 1 / 2
    let eD : ℝ := 4 / 3
    let x := ebsAnalyticX R' μ
    let ρ := ebsAnalyticRho R' x
    ResourceParams.IsValid (ResourceParams.unit eC eD) ∧
      x = 3 / 5 ∧
      (ρ .a = 24 / 235 ∧ ρ .b = 63 / 235 ∧ ρ .c = 12 / 235 ∧
        ρ .d = 28 / 235 ∧ ρ .e = 12 / 47 ∧ ρ .f = 48 / 235) ∧
      (∀ i : PairType, 0 < ρ i) ∧
      ρ ∈ densitySimplex ∧
      (∀ i : PairType, ebsRateRHS μ R' ρ i = 0) ∧
      ebsCoupledSteady eC eD R' μ := by
  intro R' μ eC eD x ρ
  have hx : x = 3 / 5 := ebsAnalyticX_witness
  have hden_val : ebsAnalyticDen R' x = -94 / 2025 := by
    rw [hx, ebsAnalyticDen_def]; norm_num
  have hden_ne : ebsAnalyticDen R' x ≠ 0 := by rw [hden_val]; norm_num
  have ha : ρ .a = 24 / 235 := by
    dsimp only [ρ]; rw [hx, ebsAnalyticRho_a, ebsAnalyticDen_def]; norm_num
  have hb : ρ .b = 63 / 235 := by
    dsimp only [ρ]; rw [hx, ebsAnalyticRho_b, ebsAnalyticDen_def]; norm_num
  have hc : ρ .c = 12 / 235 := by
    dsimp only [ρ]; rw [hx, ebsAnalyticRho_c, ebsAnalyticDen_def]; norm_num
  have hd : ρ .d = 28 / 235 := by
    dsimp only [ρ]; rw [hx, ebsAnalyticRho_d, ebsAnalyticDen_def]; norm_num
  have he : ρ .e = 12 / 47 := by
    dsimp only [ρ]; rw [hx, ebsAnalyticRho_e, ebsAnalyticDen_def]; norm_num
  have hf : ρ .f = 48 / 235 := by
    dsimp only [ρ]; rw [hx, ebsAnalyticRho_f, ebsAnalyticDen_def]; norm_num
  have hpos : ∀ i : PairType, 0 < ρ i := by
    intro i; cases i <;> [rw [ha]; rw [hb]; rw [hc]; rw [hd]; rw [he]; rw [hf]] <;> norm_num
  have hsimp : ρ ∈ densitySimplex := by
    rw [mem_densitySimplex_iff]
    exact ⟨fun i ↦ (hpos i).le, ebsAnalyticRho_sum R' x hden_ne⟩
  have hRHS : ∀ i : PairType, ebsRateRHS μ R' ρ i = 0 := by
    refine ebsRateRHS_ebsAnalyticX_eq_zero ?_ ?_ rfl ?_ ?_ hden_ne
    · rw [ebsAnalyticG1_def]; norm_num
    · rw [ebsAnalyticG2_def]; norm_num
    · rw [hx]; norm_num
    · rw [hx]; norm_num
  have hcoup : ebsCoupledSteady eC eD R' μ := by
    rw [ebsCoupledSteady_def, coupledResourceSteady_def, ebsAnalyticX_witness]
    norm_num
  refine ⟨ResourceParams.isValid_unit (by norm_num) (by norm_num) (by norm_num),
    hx, ⟨ha, hb, hc, hd, he, hf⟩, hpos, hsimp, hRHS, hcoup⟩

end

end

end Papers.arxiv_2403_10938
