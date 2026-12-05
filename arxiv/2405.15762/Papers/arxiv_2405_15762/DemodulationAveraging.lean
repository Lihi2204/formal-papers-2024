module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Hugo Pereira Rodrigues, Tiago Roux
   Oliveira, Miroslav Krstić, Tamer Başar, "Sliding-Mode Nash Equilibrium Seeking for a
   Quadratic Duopoly Game", arXiv:2405.15762, https://arxiv.org/abs/2405.15762. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15762.Defs
public import Papers.arxiv_2405_15762.NashEquilibrium
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Demodulation Expansion, Common Period, and Exact Averaging

This module proves the exact trigonometric expansion of the demodulated pseudogradient
estimates `Ĝ₁(t) = M₁(t) J₁(θ* + θ̃ + S(t))` and `Ĝ₂(t) = M₂(t) J₂(θ* + θ̃ + S(t))`, constructs
a common period `T > 0` for distinct positive rational frequency multipliers, establishes the
exact shifted-period averages of `ℋ(t)`, `δ(t)`, their derivatives, and `Ĝ(t, θ* + θ̃)`, and
formalizes the counterexamples for the printed expansion and time-scaling discrepancies.

## Main declarations

- `Papers.arxiv_2405_15762.pseudoGradEst_zero_expansion`, `pseudoGradEst_one_expansion`,
  `pseudoGradEst_sub_lin`: exact trigonometric decomposition of `Ĝ₁(t)` and `Ĝ₂(t)`.
- `Papers.arxiv_2405_15762.HasCommonPeriod`, `exists_commonPeriod_of_rat`: commensurate
  probing frequencies and existence of a common period `T > 0`.
- `Papers.arxiv_2405_15762.average_scriptH_eq_hessian`, `average_deltaVec_eq_zero`,
  `average_deriv_scriptH_eq_zero`, `average_deriv_deltaVec_eq_zero`,
  `average_pseudoGradEst_eq`, `average_augmented_rhs_eq`: exact period averages over any
  interval `[a, a + T]`.
- `Papers.arxiv_2405_15762.deriv_comp_div_omega`, `timeScaled_chain_rule_discrepancy`: exact
  time-scaling chain rule for `t̄ = ω t`.
- `Papers.arxiv_2405_15762.scriptH11Printed`, `delta1Printed`,
  `exists_scriptH11Printed_ne_exact`, `exists_delta1Printed_nonzero_mean`: counterexamples to
  the verbatim printed expansion formulas in Section II-A.

## Source correspondence

Corresponds to `VSS_2024_SMC-NES_v10.tex` (`arXiv:2405.15762`),
Section II-A (`\label{eq:hatG1_20240318}`–`\label{eq:hatG2_v2_20240318}`), Section II-C (line
425), Section II-D (`\label{eq:period_T}`–`\label{eq:dotTildeTheta_v2_20240319}`), and
Section II-E (`\label{eq:dotXav_event_1}`–`\label{eq:hatGav_event_1}`).

## Formalization Notes

Documents and formalizes the printed sign/index errors in `ℋᵢⱼ(t)` and `δᵢ(t)` (Section II-A,
lines 279–337) and the missing `ω` chain-rule factor in `\label{eq:dotHatG_v2_20240319}` (line
440); see `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2405_15762

public section

open Matrix MeasureTheory intervalIntegral

/-! ## 1. Exact Trigonometric Expansion of the Pseudogradient Estimate -/

private lemma two_sin_sq (x : ℝ) : 2 * Real.sin x ^ 2 = 1 - Real.cos (2 * x) := by
  have h := Real.cos_two_mul x
  have hsc := Real.sin_sq_add_cos_sq x
  linarith

private lemma two_sin_mul_sin (x y : ℝ) :
    2 * Real.sin x * Real.sin y = Real.cos (x - y) - Real.cos (x + y) := by
  rw [Real.cos_sub, Real.cos_add]
  ring

private lemma four_sin_cube (x : ℝ) :
    4 * Real.sin x ^ 3 = 3 * Real.sin x - Real.sin (3 * x) := by
  have h3 : Real.sin (3 * x) = Real.sin (2 * x + x) := by ring_nf
  rw [h3, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
  have hsc := Real.sin_sq_add_cos_sq x
  linear_combination 4 * Real.sin x * hsc

private lemma four_sin_mul_sin_sq (x y : ℝ) :
    4 * Real.sin x * Real.sin y ^ 2 =
      2 * Real.sin x - Real.sin (x - 2 * y) - Real.sin (x + 2 * y) := by
  rw [Real.sin_sub, Real.sin_add, Real.cos_two_mul]
  have hsc := Real.sin_sq_add_cos_sq y
  linear_combination 4 * Real.sin x * hsc

private lemma two_sin_sq_mul_sin (x y : ℝ) :
    2 * Real.sin x ^ 2 * Real.sin y =
      Real.sin y + Real.sin (2 * x - y) / 2 - Real.sin (2 * x + y) / 2 := by
  rw [Real.sin_sub, Real.sin_add, Real.cos_two_mul]
  have hsc := Real.sin_sq_add_cos_sq x
  linear_combination 2 * Real.sin y * hsc

/-- Exact trigonometric expansion of player 1's demodulated pseudogradient estimate
`Ĝ₁(t) = M₁(t) J₁(θ* + θ̃ + S(t))`. -/
theorem pseudoGradEst_zero_expansion (g : DuopolyGame) (p : NESParams) (ha₁ : p.a₁ ≠ 0)
    (θStar θTilde : Fin 2 → ℝ) (t : ℝ) :
    pseudoGradEst g p t (θStar + θTilde) 0 =
      g.pseudogradient θStar 0 +
      scriptH11 g p θStar t * θTilde 0 + scriptH12 g p θStar t * θTilde 1 +
      (g.h11₁ / p.a₁) * Real.sin (p.ω₁ * t) * (θTilde 0) ^ 2 +
      (g.h22₁ / p.a₁) * Real.sin (p.ω₁ * t) * (θTilde 1) ^ 2 +
      (2 * g.h12₁ / p.a₁) * Real.sin (p.ω₁ * t) * θTilde 0 * θTilde 1 +
      delta1 g p θStar t := by
  simp only [pseudoGradEst_apply, NESParams.demodSignal_zero, DuopolyGame.payoff_zero,
    DuopolyGame.payoff1_apply, Pi.add_apply, NESParams.probingSignal_zero,
    NESParams.probingSignal_one, DuopolyGame.pseudogradient_zero, scriptH11_def,
    scriptH12_def, delta1_def]
  have hsq1 : Real.sin (p.ω₁ * t) ^ 2 = (1 - Real.cos (2 * p.ω₁ * t)) / 2 := by
    have h := two_sin_sq (p.ω₁ * t)
    have ha : 2 * (p.ω₁ * t) = 2 * p.ω₁ * t := by ring
    rw [ha] at h
    linarith
  have h12 : Real.sin (p.ω₁ * t) * Real.sin (p.ω₂ * t) =
      (Real.cos ((p.ω₁ - p.ω₂) * t) - Real.cos ((p.ω₁ + p.ω₂) * t)) / 2 := by
    have h := two_sin_mul_sin (p.ω₁ * t) (p.ω₂ * t)
    have ha1 : p.ω₁ * t - p.ω₂ * t = (p.ω₁ - p.ω₂) * t := by ring
    have ha2 : p.ω₁ * t + p.ω₂ * t = (p.ω₁ + p.ω₂) * t := by ring
    rw [ha1, ha2] at h
    linarith
  have hcu1 : Real.sin (p.ω₁ * t) ^ 3 =
      (3 * Real.sin (p.ω₁ * t) - Real.sin (3 * p.ω₁ * t)) / 4 := by
    have h := four_sin_cube (p.ω₁ * t)
    have ha : 3 * (p.ω₁ * t) = 3 * p.ω₁ * t := by ring
    rw [ha] at h
    linarith
  have hs122 : Real.sin (p.ω₁ * t) * Real.sin (p.ω₂ * t) ^ 2 =
      (2 * Real.sin (p.ω₁ * t) - Real.sin ((p.ω₁ - 2 * p.ω₂) * t) -
        Real.sin ((p.ω₁ + 2 * p.ω₂) * t)) / 4 := by
    have h := four_sin_mul_sin_sq (p.ω₁ * t) (p.ω₂ * t)
    have ha1 : p.ω₁ * t - 2 * (p.ω₂ * t) = (p.ω₁ - 2 * p.ω₂) * t := by ring
    have ha2 : p.ω₁ * t + 2 * (p.ω₂ * t) = (p.ω₁ + 2 * p.ω₂) * t := by ring
    rw [ha1, ha2] at h
    linarith
  have hs112 : Real.sin (p.ω₁ * t) ^ 2 * Real.sin (p.ω₂ * t) =
      (2 * Real.sin (p.ω₂ * t) + Real.sin ((2 * p.ω₁ - p.ω₂) * t) -
        Real.sin ((2 * p.ω₁ + p.ω₂) * t)) / 4 := by
    have h := two_sin_sq_mul_sin (p.ω₁ * t) (p.ω₂ * t)
    have ha1 : 2 * (p.ω₁ * t) - p.ω₂ * t = (2 * p.ω₁ - p.ω₂) * t := by ring
    have ha2 : 2 * (p.ω₁ * t) + p.ω₂ * t = (2 * p.ω₁ + p.ω₂) * t := by ring
    rw [ha1, ha2] at h
    linarith
  have hpoly :
      2 / p.a₁ * Real.sin (p.ω₁ * t) *
        (g.h11₁ / 2 * (θStar 0 + θTilde 0 + p.a₁ * Real.sin (p.ω₁ * t)) ^ 2 +
          g.h22₁ / 2 * (θStar 1 + θTilde 1 + p.a₂ * Real.sin (p.ω₂ * t)) ^ 2 +
          g.h12₁ * (θStar 0 + θTilde 0 + p.a₁ * Real.sin (p.ω₁ * t)) *
            (θStar 1 + θTilde 1 + p.a₂ * Real.sin (p.ω₂ * t)) +
          g.lin1₁ * (θStar 0 + θTilde 0 + p.a₁ * Real.sin (p.ω₁ * t)) +
          g.lin2₁ * (θStar 1 + θTilde 1 + p.a₂ * Real.sin (p.ω₂ * t)) + g.c₁) =
      (2 * g.h11₁ * (θStar 0 + θTilde 0) + 2 * g.h12₁ * (θStar 1 + θTilde 1) + 2 * g.lin1₁) *
          Real.sin (p.ω₁ * t) ^ 2 +
        (2 * p.a₂ / p.a₁ * (g.h22₁ * (θStar 1 + θTilde 1) + g.h12₁ * (θStar 0 + θTilde 0) +
          g.lin2₁)) * (Real.sin (p.ω₁ * t) * Real.sin (p.ω₂ * t)) +
        (g.h11₁ * p.a₁) * Real.sin (p.ω₁ * t) ^ 3 +
        (g.h22₁ * p.a₂ ^ 2 / p.a₁) * (Real.sin (p.ω₁ * t) * Real.sin (p.ω₂ * t) ^ 2) +
        (2 * g.h12₁ * p.a₂) * (Real.sin (p.ω₁ * t) ^ 2 * Real.sin (p.ω₂ * t)) +
        (2 / p.a₁) * (g.h11₁ / 2 * (θStar 0 + θTilde 0) ^ 2 +
          g.h22₁ / 2 * (θStar 1 + θTilde 1) ^ 2 +
          g.h12₁ * (θStar 0 + θTilde 0) * (θStar 1 + θTilde 1) +
          g.lin1₁ * (θStar 0 + θTilde 0) + g.lin2₁ * (θStar 1 + θTilde 1) + g.c₁) *
          Real.sin (p.ω₁ * t) := by
    field_simp [ha₁]
    ring
  rw [hpoly, hs112, hs122, hcu1, h12, hsq1]
  field_simp [ha₁]
  ring

/-- Exact trigonometric expansion of player 2's demodulated pseudogradient estimate
`Ĝ₂(t) = M₂(t) J₂(θ* + θ̃ + S(t))`. -/
theorem pseudoGradEst_one_expansion (g : DuopolyGame) (p : NESParams) (ha₂ : p.a₂ ≠ 0)
    (θStar θTilde : Fin 2 → ℝ) (t : ℝ) :
    pseudoGradEst g p t (θStar + θTilde) 1 =
      g.pseudogradient θStar 1 +
      scriptH21 g p θStar t * θTilde 0 + scriptH22 g p θStar t * θTilde 1 +
      (g.h11₂ / p.a₂) * Real.sin (p.ω₂ * t) * (θTilde 0) ^ 2 +
      (g.h22₂ / p.a₂) * Real.sin (p.ω₂ * t) * (θTilde 1) ^ 2 +
      (2 * g.h21₂ / p.a₂) * Real.sin (p.ω₂ * t) * θTilde 0 * θTilde 1 +
      delta2 g p θStar t := by
  simp only [pseudoGradEst_apply, NESParams.demodSignal_one, DuopolyGame.payoff_one,
    DuopolyGame.payoff2_apply, Pi.add_apply, NESParams.probingSignal_zero,
    NESParams.probingSignal_one, DuopolyGame.pseudogradient_one, scriptH21_def,
    scriptH22_def, delta2_def]
  have hsq2 : Real.sin (p.ω₂ * t) ^ 2 = (1 - Real.cos (2 * p.ω₂ * t)) / 2 := by
    have h := two_sin_sq (p.ω₂ * t)
    have ha : 2 * (p.ω₂ * t) = 2 * p.ω₂ * t := by ring
    rw [ha] at h
    linarith
  have h21 : Real.sin (p.ω₂ * t) * Real.sin (p.ω₁ * t) =
      (Real.cos ((p.ω₂ - p.ω₁) * t) - Real.cos ((p.ω₂ + p.ω₁) * t)) / 2 := by
    have h := two_sin_mul_sin (p.ω₂ * t) (p.ω₁ * t)
    have ha1 : p.ω₂ * t - p.ω₁ * t = (p.ω₂ - p.ω₁) * t := by ring
    have ha2 : p.ω₂ * t + p.ω₁ * t = (p.ω₂ + p.ω₁) * t := by ring
    rw [ha1, ha2] at h
    linarith
  have hcu2 : Real.sin (p.ω₂ * t) ^ 3 =
      (3 * Real.sin (p.ω₂ * t) - Real.sin (3 * p.ω₂ * t)) / 4 := by
    have h := four_sin_cube (p.ω₂ * t)
    have ha : 3 * (p.ω₂ * t) = 3 * p.ω₂ * t := by ring
    rw [ha] at h
    linarith
  have hs211 : Real.sin (p.ω₂ * t) * Real.sin (p.ω₁ * t) ^ 2 =
      (2 * Real.sin (p.ω₂ * t) - Real.sin ((p.ω₂ - 2 * p.ω₁) * t) -
        Real.sin ((p.ω₂ + 2 * p.ω₁) * t)) / 4 := by
    have h := four_sin_mul_sin_sq (p.ω₂ * t) (p.ω₁ * t)
    have ha1 : p.ω₂ * t - 2 * (p.ω₁ * t) = (p.ω₂ - 2 * p.ω₁) * t := by ring
    have ha2 : p.ω₂ * t + 2 * (p.ω₁ * t) = (p.ω₂ + 2 * p.ω₁) * t := by ring
    rw [ha1, ha2] at h
    linarith
  have hs221 : Real.sin (p.ω₂ * t) ^ 2 * Real.sin (p.ω₁ * t) =
      (2 * Real.sin (p.ω₁ * t) + Real.sin ((2 * p.ω₂ - p.ω₁) * t) -
        Real.sin ((2 * p.ω₂ + p.ω₁) * t)) / 4 := by
    have h := two_sin_sq_mul_sin (p.ω₂ * t) (p.ω₁ * t)
    have ha1 : 2 * (p.ω₂ * t) - p.ω₁ * t = (2 * p.ω₂ - p.ω₁) * t := by ring
    have ha2 : 2 * (p.ω₂ * t) + p.ω₁ * t = (2 * p.ω₂ + p.ω₁) * t := by ring
    rw [ha1, ha2] at h
    linarith
  have hpoly :
      2 / p.a₂ * Real.sin (p.ω₂ * t) *
        (g.h11₂ / 2 * (θStar 0 + θTilde 0 + p.a₁ * Real.sin (p.ω₁ * t)) ^ 2 +
          g.h22₂ / 2 * (θStar 1 + θTilde 1 + p.a₂ * Real.sin (p.ω₂ * t)) ^ 2 +
          g.h21₂ * (θStar 0 + θTilde 0 + p.a₁ * Real.sin (p.ω₁ * t)) *
            (θStar 1 + θTilde 1 + p.a₂ * Real.sin (p.ω₂ * t)) +
          g.lin1₂ * (θStar 0 + θTilde 0 + p.a₁ * Real.sin (p.ω₁ * t)) +
          g.lin2₂ * (θStar 1 + θTilde 1 + p.a₂ * Real.sin (p.ω₂ * t)) + g.c₂) =
      (2 * g.h22₂ * (θStar 1 + θTilde 1) + 2 * g.h21₂ * (θStar 0 + θTilde 0) + 2 * g.lin2₂) *
          Real.sin (p.ω₂ * t) ^ 2 +
        (2 * p.a₁ / p.a₂ * (g.h11₂ * (θStar 0 + θTilde 0) + g.h21₂ * (θStar 1 + θTilde 1) +
          g.lin1₂)) * (Real.sin (p.ω₂ * t) * Real.sin (p.ω₁ * t)) +
        (g.h22₂ * p.a₂) * Real.sin (p.ω₂ * t) ^ 3 +
        (g.h11₂ * p.a₁ ^ 2 / p.a₂) * (Real.sin (p.ω₂ * t) * Real.sin (p.ω₁ * t) ^ 2) +
        (2 * g.h21₂ * p.a₁) * (Real.sin (p.ω₂ * t) ^ 2 * Real.sin (p.ω₁ * t)) +
        (2 / p.a₂) * (g.h11₂ / 2 * (θStar 0 + θTilde 0) ^ 2 +
          g.h22₂ / 2 * (θStar 1 + θTilde 1) ^ 2 +
          g.h21₂ * (θStar 0 + θTilde 0) * (θStar 1 + θTilde 1) +
          g.lin1₂ * (θStar 0 + θTilde 0) + g.lin2₂ * (θStar 1 + θTilde 1) + g.c₂) *
          Real.sin (p.ω₂ * t) := by
    field_simp [ha₂]
    ring
  rw [hpoly, hs221, hs211, hcu2, h21, hsq2]
  field_simp [ha₂]
  ring

/-- At a Nash equilibrium (`G(θ*) = 0`), the difference between the exact and linearized
pseudogradient estimates consists purely of the quadratic terms in `θ̃`. -/
theorem pseudoGradEst_sub_lin (g : DuopolyGame) (p : NESParams) (ha₁ : p.a₁ ≠ 0) (ha₂ : p.a₂ ≠ 0)
    {θStar : Fin 2 → ℝ} (hNE : g.pseudogradient θStar = 0) (θTilde : Fin 2 → ℝ) (t : ℝ) :
    pseudoGradEst g p t (θStar + θTilde) - pseudoGradEstLin g p θStar t θTilde =
      ![(g.h11₁ / p.a₁) * Real.sin (p.ω₁ * t) * (θTilde 0) ^ 2 +
          (g.h22₁ / p.a₁) * Real.sin (p.ω₁ * t) * (θTilde 1) ^ 2 +
          (2 * g.h12₁ / p.a₁) * Real.sin (p.ω₁ * t) * θTilde 0 * θTilde 1,
        (g.h11₂ / p.a₂) * Real.sin (p.ω₂ * t) * (θTilde 0) ^ 2 +
          (g.h22₂ / p.a₂) * Real.sin (p.ω₂ * t) * (θTilde 1) ^ 2 +
          (2 * g.h21₂ / p.a₂) * Real.sin (p.ω₂ * t) * θTilde 0 * θTilde 1] := by
  have h0 : g.pseudogradient θStar 0 = 0 := congrFun hNE 0
  have h1 : g.pseudogradient θStar 1 = 0 := congrFun hNE 1
  ext i
  match i with
  | 0 =>
    simp only [Pi.sub_apply, pseudoGradEstLin_def, Pi.add_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, scriptH_00, scriptH_01, deltaVec_zero, Matrix.cons_val_zero]
    rw [pseudoGradEst_zero_expansion g p ha₁ θStar θTilde t, h0]
    ring
  | 1 =>
    simp only [Pi.sub_apply, pseudoGradEstLin_def, Pi.add_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, scriptH_10, scriptH_11, deltaVec_one, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [pseudoGradEst_one_expansion g p ha₂ θStar θTilde t, h1]
    ring

/-! ## 2. Commensurate Frequencies, Common Period, and Periodicity -/

/-- `HasCommonPeriod p T` holds when `T > 0` is a common period of two distinct positive
commensurate probing frequencies `ω₁` and `ω₂`: `ω₁ T = 2π k₁`, `ω₂ T = 2π k₂` for positive
integers `k₁ ≠ k₂`. -/
def HasCommonPeriod (p : NESParams) (T : ℝ) : Prop :=
  0 < T ∧ ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ 0 < k₂ ∧ k₁ ≠ k₂ ∧
    p.ω₁ * T = 2 * Real.pi * k₁ ∧ p.ω₂ * T = 2 * Real.pi * k₂

/-- Definitional unfolding of `HasCommonPeriod`. -/
theorem hasCommonPeriod_def (p : NESParams) (T : ℝ) :
    HasCommonPeriod p T =
      (0 < T ∧ ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ 0 < k₂ ∧ k₁ ≠ k₂ ∧
        p.ω₁ * T = 2 * Real.pi * k₁ ∧ p.ω₂ * T = 2 * Real.pi * k₂) := by rfl

@[simp]
theorem hasCommonPeriod_iff {p : NESParams} {T : ℝ} :
    HasCommonPeriod p T ↔
      0 < T ∧ ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ 0 < k₂ ∧ k₁ ≠ k₂ ∧
        p.ω₁ * T = 2 * Real.pi * k₁ ∧ p.ω₂ * T = 2 * Real.pi * k₂ := by rfl

/-- Distinct positive rational frequency multipliers `q₁ ≠ q₂` and any `ω > 0` admit an explicit
common period `T = 2π (q₁.den * q₂.den) / ω`. -/
theorem exists_commonPeriod_of_rat (p : NESParams) {q₁ q₂ : ℚ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hne : q₁ ≠ q₂) (hω : 0 < p.ω)
    (h1 : p.ω₁' = (q₁ : ℝ)) (h2 : p.ω₂' = (q₂ : ℝ)) :
    HasCommonPeriod p (2 * Real.pi * ((q₁.den * q₂.den : ℕ) : ℝ) / p.ω) := by
  have hd₁ : (0 : ℕ) < q₁.den := q₁.pos
  have hd₂ : (0 : ℕ) < q₂.den := q₂.pos
  have hnum₁ : 0 < q₁.num := Rat.num_pos.mpr hq₁
  have hnum₂ : 0 < q₂.num := Rat.num_pos.mpr hq₂
  set k₁ : ℕ := q₁.num.toNat * q₂.den
  set k₂ : ℕ := q₂.num.toNat * q₁.den
  have hk₁_cast : (k₁ : ℤ) = q₁.num * q₂.den := by
    simp only [k₁, Nat.cast_mul, Int.toNat_of_nonneg hnum₁.le]
  have hk₂_cast : (k₂ : ℤ) = q₂.num * q₁.den := by
    simp only [k₂, Nat.cast_mul, Int.toNat_of_nonneg hnum₂.le]
  have hT_pos : 0 < 2 * Real.pi * ((q₁.den * q₂.den : ℕ) : ℝ) / p.ω := by
    apply div_pos _ hω
    exact mul_pos (mul_pos (by norm_num) Real.pi_pos) (Nat.cast_pos.mpr (Nat.mul_pos hd₁ hd₂))
  refine ⟨hT_pos, k₁, k₂, Nat.mul_pos (by omega) hd₂,
    Nat.mul_pos (by omega) hd₁, ?_, ?_, ?_⟩
  · intro heq
    apply hne
    have hzeq : q₁.num * (q₂.den : ℤ) = q₂.num * (q₁.den : ℤ) := by
      rw [← hk₁_cast, ← hk₂_cast, heq]
    have hq1 : (q₁ : ℚ) = (q₁.num : ℚ) / (q₁.den : ℚ) := (Rat.num_div_den q₁).symm
    have hq2 : (q₂ : ℚ) = (q₂.num : ℚ) / (q₂.den : ℚ) := (Rat.num_div_den q₂).symm
    rw [hq1, hq2, div_eq_div_iff (Nat.cast_ne_zero.mpr hd₁.ne') (Nat.cast_ne_zero.mpr hd₂.ne')]
    exact_mod_cast hzeq
  · rw [NESParams.ω₁_apply, h1, Rat.cast_def]
    have hd1r : (q₁.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd₁.ne'
    have hk1r : (k₁ : ℝ) = (q₁.num : ℝ) * (q₂.den : ℝ) := by
      exact_mod_cast hk₁_cast
    rw [hk1r, Nat.cast_mul]
    field_simp [hω.ne', hd1r]
  · rw [NESParams.ω₂_apply, h2, Rat.cast_def]
    have hd2r : (q₂.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd₂.ne'
    have hk2r : (k₂ : ℝ) = (q₂.num : ℝ) * (q₁.den : ℝ) := by
      exact_mod_cast hk₂_cast
    rw [hk2r, Nat.cast_mul]
    field_simp [hω.ne', hd2r]

private lemma sin_periodic_of_int {α T : ℝ} {m : ℤ} (hm : α * T = 2 * Real.pi * m) (t : ℝ) :
    Real.sin (α * (t + T)) = Real.sin (α * t) := by
  have h : α * (t + T) = α * t + (m : ℝ) * (2 * Real.pi) := by
    calc α * (t + T) = α * t + α * T := by ring
      _ = α * t + 2 * Real.pi * m := by rw [hm]
      _ = α * t + (m : ℝ) * (2 * Real.pi) := by ring
  rw [h, Real.sin_add_int_mul_two_pi]

private lemma cos_periodic_of_int {α T : ℝ} {m : ℤ} (hm : α * T = 2 * Real.pi * m) (t : ℝ) :
    Real.cos (α * (t + T)) = Real.cos (α * t) := by
  have h : α * (t + T) = α * t + (m : ℝ) * (2 * Real.pi) := by
    calc α * (t + T) = α * t + α * T := by ring
      _ = α * t + 2 * Real.pi * m := by rw [hm]
      _ = α * t + (m : ℝ) * (2 * Real.pi) := by ring
  rw [h, Real.cos_add_int_mul_two_pi]

private lemma harmonic_mul_period {p : NESParams} {T : ℝ} {k₁ k₂ : ℕ}
    (h1 : p.ω₁ * T = 2 * Real.pi * k₁) (h2 : p.ω₂ * T = 2 * Real.pi * k₂)
    (c₁ c₂ : ℤ) {α : ℝ} (hα : α = c₁ * p.ω₁ + c₂ * p.ω₂) :
    α * T = 2 * Real.pi * ((c₁ * k₁ + c₂ * k₂ : ℤ) : ℝ) := by
  rw [hα]
  push_cast
  linear_combination (c₁ : ℝ) * h1 + (c₂ : ℝ) * h2

/-- `scriptH` is `T`-periodic whenever `HasCommonPeriod p T`. -/
theorem scriptH_periodic {g : DuopolyGame} {p : NESParams} {T : ℝ}
    (hT : HasCommonPeriod p T) (θStar : Fin 2 → ℝ) (i j : Fin 2) (t : ℝ) :
    scriptH g p θStar (t + T) i j = scriptH g p θStar t i j := by
  obtain ⟨_, k₁, k₂, _, _, _, h1, h2⟩ := hasCommonPeriod_iff.mp hT
  have hm := fun c₁ c₂ α hα ↦ harmonic_mul_period h1 h2 c₁ c₂ (α := α) hα
  match i, j with
  | 0, 0 =>
    simp only [scriptH_00, scriptH11_def]
    rw [cos_periodic_of_int (hm 2 0 _ (by push_cast; ring)),
      sin_periodic_of_int (hm 1 0 _ (by push_cast; ring)),
      cos_periodic_of_int (hm 1 (-1) _ (by push_cast; ring)),
      cos_periodic_of_int (hm 1 1 _ (by push_cast; ring))]
  | 0, 1 =>
    simp only [scriptH_01, scriptH12_def]
    rw [cos_periodic_of_int (hm 2 0 _ (by push_cast; ring)),
      sin_periodic_of_int (hm 1 0 _ (by push_cast; ring)),
      cos_periodic_of_int (hm 1 (-1) _ (by push_cast; ring)),
      cos_periodic_of_int (hm 1 1 _ (by push_cast; ring))]
  | 1, 0 =>
    simp only [scriptH_10, scriptH21_def]
    rw [cos_periodic_of_int (hm 0 2 _ (by push_cast; ring)),
      sin_periodic_of_int (hm 0 1 _ (by push_cast; ring)),
      cos_periodic_of_int (hm (-1) 1 _ (by push_cast; ring)),
      cos_periodic_of_int (hm 1 1 _ (by push_cast; ring))]
  | 1, 1 =>
    simp only [scriptH_11, scriptH22_def]
    rw [cos_periodic_of_int (hm 0 2 _ (by push_cast; ring)),
      sin_periodic_of_int (hm 0 1 _ (by push_cast; ring)),
      cos_periodic_of_int (hm (-1) 1 _ (by push_cast; ring)),
      cos_periodic_of_int (hm 1 1 _ (by push_cast; ring))]

/-- `deltaVec` is `T`-periodic whenever `HasCommonPeriod p T`. -/
theorem deltaVec_periodic {g : DuopolyGame} {p : NESParams} {T : ℝ}
    (hT : HasCommonPeriod p T) (θStar : Fin 2 → ℝ) (i : Fin 2) (t : ℝ) :
    deltaVec g p θStar (t + T) i = deltaVec g p θStar t i := by
  obtain ⟨_, k₁, k₂, _, _, _, h1, h2⟩ := hasCommonPeriod_iff.mp hT
  have hm := fun c₁ c₂ α hα ↦ harmonic_mul_period h1 h2 c₁ c₂ (α := α) hα
  match i with
  | 0 =>
    simp only [deltaVec_zero, delta1_def]
    rw [sin_periodic_of_int (hm 1 0 _ (by push_cast; ring)),
      sin_periodic_of_int (hm 3 0 _ (by push_cast; ring)),
      sin_periodic_of_int (hm 1 (-2) _ (by push_cast; ring)),
      sin_periodic_of_int (hm 1 2 _ (by push_cast; ring)),
      sin_periodic_of_int (hm 0 1 _ (by push_cast; ring)),
      sin_periodic_of_int (hm 2 (-1) _ (by push_cast; ring)),
      sin_periodic_of_int (hm 2 1 _ (by push_cast; ring)),
      cos_periodic_of_int (hm 2 0 _ (by push_cast; ring)),
      cos_periodic_of_int (hm 1 (-1) _ (by push_cast; ring)),
      cos_periodic_of_int (hm 1 1 _ (by push_cast; ring))]
  | 1 =>
    simp only [deltaVec_one, delta2_def]
    rw [sin_periodic_of_int (hm 0 1 _ (by push_cast; ring)),
      sin_periodic_of_int (hm 0 3 _ (by push_cast; ring)),
      sin_periodic_of_int (hm (-2) 1 _ (by push_cast; ring)),
      sin_periodic_of_int (hm 2 1 _ (by push_cast; ring)),
      sin_periodic_of_int (hm 1 0 _ (by push_cast; ring)),
      sin_periodic_of_int (hm (-1) 2 _ (by push_cast; ring)),
      sin_periodic_of_int (hm 1 2 _ (by push_cast; ring)),
      cos_periodic_of_int (hm 0 2 _ (by push_cast; ring)),
      cos_periodic_of_int (hm (-1) 1 _ (by push_cast; ring)),
      cos_periodic_of_int (hm 1 1 _ (by push_cast; ring))]

/-! ## 3. Exact Shifted-Period Time Averages -/

private lemma integral_sin_period_eq_zero {α T : ℝ} {m : ℤ}
    (hm : α * T = 2 * Real.pi * m) (a : ℝ) :
    ∫ t in a..(a + T), Real.sin (α * t) = 0 := by
  by_cases hα : α = 0
  · subst hα; simp
  · have hderiv : ∀ t ∈ Set.uIcc a (a + T),
        HasDerivAt (fun s ↦ -(Real.cos (α * s) / α)) (Real.sin (α * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun s ↦ α * s) α t := by
        simpa using (hasDerivAt_id t).const_mul α
      have h2 := (Real.hasDerivAt_cos (α * t)).comp t h1
      have h3 := (h2.div_const α).neg
      convert h3 using 1
      · funext s; rfl
      · field_simp [hα]
    have hcont : Continuous (fun s ↦ Real.sin (α * s)) :=
      Real.continuous_sin.comp (continuous_const.mul continuous_id)
    rw [integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a (a + T))]
    rw [cos_periodic_of_int hm a]
    ring

private lemma integral_cos_period_eq_zero {α T : ℝ} {m : ℤ}
    (hm : α * T = 2 * Real.pi * m) (hm0 : m ≠ 0) (a : ℝ) :
    ∫ t in a..(a + T), Real.cos (α * t) = 0 := by
  have hα : α ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hm
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    have hmz : (m : ℝ) = 0 := (mul_eq_zero.mp hm.symm).resolve_left hpi
    exact hm0 (Int.cast_eq_zero.mp hmz)
  have hderiv : ∀ t ∈ Set.uIcc a (a + T),
      HasDerivAt (fun s ↦ Real.sin (α * s) / α) (Real.cos (α * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun s ↦ α * s) α t := by
      simpa using (hasDerivAt_id t).const_mul α
    have h2 := (Real.hasDerivAt_sin (α * t)).comp t h1
    convert h2.div_const α using 1
    · funext s; rfl
    · field_simp [hα]
  have hcont : Continuous (fun s ↦ Real.cos (α * s)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  rw [integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a (a + T))]
  rw [sin_periodic_of_int hm a]
  ring

private lemma intervalIntegrable_const_mul_sin (c α a b : ℝ) :
    IntervalIntegrable (fun t ↦ c * Real.sin (α * t)) volume a b :=
  (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
    |>.intervalIntegrable a b

private lemma intervalIntegrable_const_mul_cos (c α a b : ℝ) :
    IntervalIntegrable (fun t ↦ c * Real.cos (α * t)) volume a b :=
  (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
    |>.intervalIntegrable a b

/-- The shifted-period average of `ℋ(t)` over any interval `[a, a + T]` equals the constant
Hessian matrix `H`. -/
theorem average_scriptH_eq_hessian {g : DuopolyGame} {p : NESParams} {T : ℝ}
    (hT : HasCommonPeriod p T) (θStar : Fin 2 → ℝ) (i j : Fin 2) (a : ℝ) :
    (1 / T) * ∫ t in a..(a + T), scriptH g p θStar t i j = g.hessian i j := by
  obtain ⟨hTpos, k₁, k₂, hk₁, hk₂, hne, h1, h2⟩ := hasCommonPeriod_iff.mp hT
  have hm := fun c₁ c₂ α hα ↦ harmonic_mul_period h1 h2 c₁ c₂ (α := α) hα
  have havg : ∀ c₀ c₁ c₂ c₃ : ℝ, ∀ α₁ α₂ α₃ α₄ : ℝ,
      ∫ t in a..(a + T), Real.cos (α₁ * t) = 0 →
      ∫ t in a..(a + T), Real.sin (α₂ * t) = 0 →
      ∫ t in a..(a + T), Real.cos (α₃ * t) = 0 →
      ∫ t in a..(a + T), Real.cos (α₄ * t) = 0 →
      (1 / T) * ∫ t in a..(a + T),
        (c₀ - c₁ * Real.cos (α₁ * t) + c₂ * Real.sin (α₂ * t) +
          c₃ * (Real.cos (α₃ * t) - Real.cos (α₄ * t))) = c₀ := by
    intro c₀ c₁ c₂ c₃ α₁ α₂ α₃ α₄ hi1 hi2 hi3 hi4
    have hsplit : (fun t ↦ c₀ - c₁ * Real.cos (α₁ * t) + c₂ * Real.sin (α₂ * t) +
        c₃ * (Real.cos (α₃ * t) - Real.cos (α₄ * t))) =
        fun t ↦ ((c₀ - c₁ * Real.cos (α₁ * t)) + c₂ * Real.sin (α₂ * t)) +
          (c₃ * Real.cos (α₃ * t) - c₃ * Real.cos (α₄ * t)) := by
      funext t; ring
    rw [hsplit]
    have iA := intervalIntegrable_const (c := c₀) (a := a) (b := a + T) (μ := volume)
    have i1 := intervalIntegrable_const_mul_cos c₁ α₁ a (a + T)
    have i2 := intervalIntegrable_const_mul_sin c₂ α₂ a (a + T)
    have i3 := intervalIntegrable_const_mul_cos c₃ α₃ a (a + T)
    have i4 := intervalIntegrable_const_mul_cos c₃ α₄ a (a + T)
    rw [integral_add ((iA.sub i1).add i2) (i3.sub i4),
      integral_add (iA.sub i1) i2, integral_sub iA i1, integral_sub i3 i4,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hi1, hi2, hi3, hi4]
    simp only [mul_zero, sub_zero, add_zero, smul_eq_mul, add_sub_cancel_left]
    field_simp [hTpos.ne']
  match i, j with
  | 0, 0 =>
    simp only [scriptH_00, scriptH11_def, DuopolyGame.hessian_00]
    exact havg _ _ _ _ _ _ _ _
      (integral_cos_period_eq_zero (hm 2 0 _ (by push_cast; ring)) (by omega) a)
      (integral_sin_period_eq_zero (hm 1 0 _ (by push_cast; ring)) a)
      (integral_cos_period_eq_zero (hm 1 (-1) _ (by push_cast; ring)) (by omega) a)
      (integral_cos_period_eq_zero (hm 1 1 _ (by push_cast; ring)) (by omega) a)
  | 0, 1 =>
    simp only [scriptH_01, scriptH12_def, DuopolyGame.hessian_01]
    exact havg _ _ _ _ _ _ _ _
      (integral_cos_period_eq_zero (hm 2 0 _ (by push_cast; ring)) (by omega) a)
      (integral_sin_period_eq_zero (hm 1 0 _ (by push_cast; ring)) a)
      (integral_cos_period_eq_zero (hm 1 (-1) _ (by push_cast; ring)) (by omega) a)
      (integral_cos_period_eq_zero (hm 1 1 _ (by push_cast; ring)) (by omega) a)
  | 1, 0 =>
    simp only [scriptH_10, scriptH21_def, DuopolyGame.hessian_10]
    exact havg _ _ _ _ _ _ _ _
      (integral_cos_period_eq_zero (hm 0 2 _ (by push_cast; ring)) (by omega) a)
      (integral_sin_period_eq_zero (hm 0 1 _ (by push_cast; ring)) a)
      (integral_cos_period_eq_zero (hm (-1) 1 _ (by push_cast; ring)) (by omega) a)
      (integral_cos_period_eq_zero (hm 1 1 _ (by push_cast; ring)) (by omega) a)
  | 1, 1 =>
    simp only [scriptH_11, scriptH22_def, DuopolyGame.hessian_11]
    exact havg _ _ _ _ _ _ _ _
      (integral_cos_period_eq_zero (hm 0 2 _ (by push_cast; ring)) (by omega) a)
      (integral_sin_period_eq_zero (hm 0 1 _ (by push_cast; ring)) a)
      (integral_cos_period_eq_zero (hm (-1) 1 _ (by push_cast; ring)) (by omega) a)
      (integral_cos_period_eq_zero (hm 1 1 _ (by push_cast; ring)) (by omega) a)

/-- The shifted-period average of the oscillatory disturbance `δ(t)` over any interval
`[a, a + T]` vanishes identically. -/
theorem average_deltaVec_eq_zero {g : DuopolyGame} {p : NESParams} {T : ℝ}
    (hT : HasCommonPeriod p T) (θStar : Fin 2 → ℝ) (i : Fin 2) (a : ℝ) :
    (1 / T) * ∫ t in a..(a + T), deltaVec g p θStar t i = 0 := by
  obtain ⟨_, k₁, k₂, hk₁, hk₂, hne, h1, h2⟩ := hasCommonPeriod_iff.mp hT
  have hm := fun c₁ c₂ α hα ↦ harmonic_mul_period h1 h2 c₁ c₂ (α := α) hα
  have hzero : ∀ (c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 : ℝ)
      (α1 α2 α3 α4 α5 α6 α7 α8 α9 α10 α11 : ℝ),
      ∫ t in a..(a + T), Real.sin (α1 * t) = 0 →
      ∫ t in a..(a + T), Real.sin (α2 * t) = 0 →
      ∫ t in a..(a + T), Real.sin (α3 * t) = 0 →
      ∫ t in a..(a + T), Real.sin (α4 * t) = 0 →
      ∫ t in a..(a + T), Real.sin (α5 * t) = 0 →
      ∫ t in a..(a + T), Real.sin (α6 * t) = 0 →
      ∫ t in a..(a + T), Real.sin (α7 * t) = 0 →
      ∫ t in a..(a + T), Real.sin (α8 * t) = 0 →
      ∫ t in a..(a + T), Real.cos (α9 * t) = 0 →
      ∫ t in a..(a + T), Real.cos (α10 * t) = 0 →
      ∫ t in a..(a + T), Real.cos (α11 * t) = 0 →
      (1 / T) * ∫ t in a..(a + T),
        (c1 * Real.sin (α1 * t) - c2 * Real.sin (α2 * t) + c3 * Real.sin (α3 * t) -
          c4 * Real.sin (α4 * t) - c5 * Real.sin (α5 * t) + c6 * Real.sin (α6 * t) +
          c7 * Real.sin (α7 * t) - c8 * Real.sin (α8 * t) - c9 * Real.cos (α9 * t) +
          c10 * (Real.cos (α10 * t) - Real.cos (α11 * t)) + c11 * Real.sin (α1 * t)) = 0 := by
    intro c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 α1 α2 α3 α4 α5 α6 α7 α8 α9 α10 α11
      j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
    have h1 := intervalIntegrable_const_mul_sin c1 α1 a (a + T)
    have h2 := intervalIntegrable_const_mul_sin c2 α2 a (a + T)
    have h3 := intervalIntegrable_const_mul_sin c3 α3 a (a + T)
    have h4 := intervalIntegrable_const_mul_sin c4 α4 a (a + T)
    have h5 := intervalIntegrable_const_mul_sin c5 α5 a (a + T)
    have h6 := intervalIntegrable_const_mul_sin c6 α6 a (a + T)
    have h7 := intervalIntegrable_const_mul_sin c7 α7 a (a + T)
    have h8 := intervalIntegrable_const_mul_sin c8 α8 a (a + T)
    have h9 := intervalIntegrable_const_mul_cos c9 α9 a (a + T)
    have h10a := intervalIntegrable_const_mul_cos c10 α10 a (a + T)
    have h10b := intervalIntegrable_const_mul_cos c10 α11 a (a + T)
    have h11 := intervalIntegrable_const_mul_sin c11 α1 a (a + T)
    have h10 : IntervalIntegrable
        (fun t ↦ c10 * (Real.cos (α10 * t) - Real.cos (α11 * t))) volume a (a + T) := by
      have : (fun t ↦ c10 * (Real.cos (α10 * t) - Real.cos (α11 * t))) =
          fun t ↦ c10 * Real.cos (α10 * t) - c10 * Real.cos (α11 * t) := by funext t; ring
      rw [this]; exact h10a.sub h10b
    have hi10 : ∫ t in a..(a + T), c10 * (Real.cos (α10 * t) - Real.cos (α11 * t)) = 0 := by
      have : (fun t ↦ c10 * (Real.cos (α10 * t) - Real.cos (α11 * t))) =
          fun t ↦ c10 * Real.cos (α10 * t) - c10 * Real.cos (α11 * t) := by funext t; ring
      rw [this, integral_sub h10a h10b, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, j10, j11]
      ring
    rw [integral_add
        (((((((((h1.sub h2).add h3).sub h4).sub h5).add h6).add h7).sub h8).sub h9).add h10) h11,
      integral_add ((((((((h1.sub h2).add h3).sub h4).sub h5).add h6).add h7).sub h8).sub h9) h10,
      integral_sub (((((((h1.sub h2).add h3).sub h4).sub h5).add h6).add h7).sub h8) h9,
      integral_sub ((((((h1.sub h2).add h3).sub h4).sub h5).add h6).add h7) h8,
      integral_add (((((h1.sub h2).add h3).sub h4).sub h5).add h6) h7,
      integral_add ((((h1.sub h2).add h3).sub h4).sub h5) h6,
      integral_sub (((h1.sub h2).add h3).sub h4) h5,
      integral_sub ((h1.sub h2).add h3) h4,
      integral_add (h1.sub h2) h3,
      integral_sub h1 h2,
      hi10, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      j1, j2, j3, j4, j5, j6, j7, j8, j9]
    ring
  match i with
  | 0 =>
    simp only [deltaVec_zero, delta1_def]
    exact hzero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (integral_sin_period_eq_zero (hm 1 0 _ (by push_cast; ring)) a)
      (integral_sin_period_eq_zero (hm 3 0 _ (by push_cast; ring)) a)
      (integral_sin_period_eq_zero (hm 1 0 _ (by push_cast; ring)) a)
      (integral_sin_period_eq_zero (hm 1 (-2) _ (by push_cast; ring)) a)
      (integral_sin_period_eq_zero (hm 1 2 _ (by push_cast; ring)) a)
      (integral_sin_period_eq_zero (hm 0 1 _ (by push_cast; ring)) a)
      (integral_sin_period_eq_zero (hm 2 (-1) _ (by push_cast; ring)) a)
      (integral_sin_period_eq_zero (hm 2 1 _ (by push_cast; ring)) a)
      (integral_cos_period_eq_zero (hm 2 0 _ (by push_cast; ring)) (by omega) a)
      (integral_cos_period_eq_zero (hm 1 (-1) _ (by push_cast; ring)) (by omega) a)
      (integral_cos_period_eq_zero (hm 1 1 _ (by push_cast; ring)) (by omega) a)
  | 1 =>
    simp only [deltaVec_one, delta2_def]
    exact hzero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (integral_sin_period_eq_zero (hm 0 1 _ (by push_cast; ring)) a)
      (integral_sin_period_eq_zero (hm 0 3 _ (by push_cast; ring)) a)
      (integral_sin_period_eq_zero (hm 0 1 _ (by push_cast; ring)) a)
      (integral_sin_period_eq_zero (hm (-2) 1 _ (by push_cast; ring)) a)
      (integral_sin_period_eq_zero (hm 2 1 _ (by push_cast; ring)) a)
      (integral_sin_period_eq_zero (hm 1 0 _ (by push_cast; ring)) a)
      (integral_sin_period_eq_zero (hm (-1) 2 _ (by push_cast; ring)) a)
      (integral_sin_period_eq_zero (hm 1 2 _ (by push_cast; ring)) a)
      (integral_cos_period_eq_zero (hm 0 2 _ (by push_cast; ring)) (by omega) a)
      (integral_cos_period_eq_zero (hm (-1) 1 _ (by push_cast; ring)) (by omega) a)
      (integral_cos_period_eq_zero (hm 1 1 _ (by push_cast; ring)) (by omega) a)

private lemma contDiff_trig_linear_comb_deriv_zero {f : ℝ → ℝ} {T : ℝ}
    (hf : ContDiff ℝ 1 f) (hper : ∀ t, f (t + T) = f t) (a : ℝ) :
    (1 / T) * ∫ t in a..(a + T), deriv f t = 0 := by
  have hderiv : ∀ t ∈ Set.uIcc a (a + T), HasDerivAt f (deriv f t) t :=
    fun t _ ↦ (hf.differentiable (by norm_num) t).hasDerivAt
  have hcont : Continuous (deriv f) := hf.continuous_deriv le_rfl
  rw [integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a (a + T)),
    hper a, sub_self, mul_zero]

private lemma contDiff_sin_mul (α : ℝ) : ContDiff ℝ 1 (fun t : ℝ ↦ Real.sin (α * t)) :=
  (Real.contDiff_sin.of_le le_top).comp (contDiff_const.mul contDiff_id)

private lemma contDiff_cos_mul (α : ℝ) : ContDiff ℝ 1 (fun t : ℝ ↦ Real.cos (α * t)) :=
  (Real.contDiff_cos.of_le le_top).comp (contDiff_const.mul contDiff_id)

private lemma contDiff_scriptH (g : DuopolyGame) (p : NESParams) (θStar : Fin 2 → ℝ)
    (i j : Fin 2) : ContDiff ℝ 1 (fun s ↦ scriptH g p θStar s i j) := by
  match i, j with
  | 0, 0 =>
    simp only [scriptH_00, scriptH11_def]
    exact (((contDiff_const.sub (contDiff_const.mul (contDiff_cos_mul _))).add
      (contDiff_const.mul (contDiff_sin_mul _))).add
      (contDiff_const.mul ((contDiff_cos_mul _).sub (contDiff_cos_mul _))))
  | 0, 1 =>
    simp only [scriptH_01, scriptH12_def]
    exact (((contDiff_const.sub (contDiff_const.mul (contDiff_cos_mul _))).add
      (contDiff_const.mul (contDiff_sin_mul _))).add
      (contDiff_const.mul ((contDiff_cos_mul _).sub (contDiff_cos_mul _))))
  | 1, 0 =>
    simp only [scriptH_10, scriptH21_def]
    exact (((contDiff_const.sub (contDiff_const.mul (contDiff_cos_mul _))).add
      (contDiff_const.mul (contDiff_sin_mul _))).add
      (contDiff_const.mul ((contDiff_cos_mul _).sub (contDiff_cos_mul _))))
  | 1, 1 =>
    simp only [scriptH_11, scriptH22_def]
    exact (((contDiff_const.sub (contDiff_const.mul (contDiff_cos_mul _))).add
      (contDiff_const.mul (contDiff_sin_mul _))).add
      (contDiff_const.mul ((contDiff_cos_mul _).sub (contDiff_cos_mul _))))

private lemma contDiff_deltaVec (g : DuopolyGame) (p : NESParams) (θStar : Fin 2 → ℝ)
    (i : Fin 2) : ContDiff ℝ 1 (fun s ↦ deltaVec g p θStar s i) := by
  match i with
  | 0 =>
    simp only [deltaVec_zero, delta1_def]
    exact ((((((((((contDiff_const.mul (contDiff_sin_mul _)).sub
      (contDiff_const.mul (contDiff_sin_mul _))).add
      (contDiff_const.mul (contDiff_sin_mul _))).sub
      (contDiff_const.mul (contDiff_sin_mul _))).sub
      (contDiff_const.mul (contDiff_sin_mul _))).add
      (contDiff_const.mul (contDiff_sin_mul _))).add
      (contDiff_const.mul (contDiff_sin_mul _))).sub
      (contDiff_const.mul (contDiff_sin_mul _))).sub
      (contDiff_const.mul (contDiff_cos_mul _))).add
      (contDiff_const.mul ((contDiff_cos_mul _).sub (contDiff_cos_mul _)))).add
      (contDiff_const.mul (contDiff_sin_mul _))
  | 1 =>
    simp only [deltaVec_one, delta2_def]
    exact ((((((((((contDiff_const.mul (contDiff_sin_mul _)).sub
      (contDiff_const.mul (contDiff_sin_mul _))).add
      (contDiff_const.mul (contDiff_sin_mul _))).sub
      (contDiff_const.mul (contDiff_sin_mul _))).sub
      (contDiff_const.mul (contDiff_sin_mul _))).add
      (contDiff_const.mul (contDiff_sin_mul _))).add
      (contDiff_const.mul (contDiff_sin_mul _))).sub
      (contDiff_const.mul (contDiff_sin_mul _))).sub
      (contDiff_const.mul (contDiff_cos_mul _))).add
      (contDiff_const.mul ((contDiff_cos_mul _).sub (contDiff_cos_mul _)))).add
      (contDiff_const.mul (contDiff_sin_mul _))

/-- The shifted-period average of `dℋ/dt` over `[a, a + T]` vanishes identically. -/
theorem average_deriv_scriptH_eq_zero {g : DuopolyGame} {p : NESParams} {T : ℝ}
    (hT : HasCommonPeriod p T) (θStar : Fin 2 → ℝ) (i j : Fin 2) (a : ℝ) :
    (1 / T) * ∫ t in a..(a + T), deriv (fun s ↦ scriptH g p θStar s i j) t = 0 :=
  contDiff_trig_linear_comb_deriv_zero (contDiff_scriptH g p θStar i j)
    (scriptH_periodic hT θStar i j) a

/-- The shifted-period average of `dδ/dt` over `[a, a + T]` vanishes identically. -/
theorem average_deriv_deltaVec_eq_zero {g : DuopolyGame} {p : NESParams} {T : ℝ}
    (hT : HasCommonPeriod p T) (θStar : Fin 2 → ℝ) (i : Fin 2) (a : ℝ) :
    (1 / T) * ∫ t in a..(a + T), deriv (fun s ↦ deltaVec g p θStar s i) t = 0 :=
  contDiff_trig_linear_comb_deriv_zero (contDiff_deltaVec g p θStar i)
    (deltaVec_periodic hT θStar i) a

/-- Exact shifted-period average of the full nonlinear pseudogradient estimate
`Ĝ(t, θ* + θ̃)` over any interval `[a, a + T]`: even including quadratic terms in `θ̃`, the
average equals `G(θ*) + H θ̃`. -/
theorem average_pseudoGradEst_eq {g : DuopolyGame} {p : NESParams} {T : ℝ}
    (ha₁ : p.a₁ ≠ 0) (ha₂ : p.a₂ ≠ 0) (hT : HasCommonPeriod p T)
    (θStar θTilde : Fin 2 → ℝ) (i : Fin 2) (a : ℝ) :
    (1 / T) * ∫ t in a..(a + T), pseudoGradEst g p t (θStar + θTilde) i =
      g.pseudogradient θStar i + (g.hessian *ᵥ θTilde) i := by
  obtain ⟨hTpos, k₁, k₂, _, _, _, h1, h2⟩ := hasCommonPeriod_iff.mp hT
  have hw1 : p.ω₁ * T = 2 * Real.pi * ((k₁ : ℤ) : ℝ) := by simpa using h1
  have hw2 : p.ω₂ * T = 2 * Real.pi * ((k₂ : ℤ) : ℝ) := by simpa using h2
  have hH00 := average_scriptH_eq_hessian (g := g) hT θStar 0 0 a
  have hH01 := average_scriptH_eq_hessian (g := g) hT θStar 0 1 a
  have hH10 := average_scriptH_eq_hessian (g := g) hT θStar 1 0 a
  have hH11 := average_scriptH_eq_hessian (g := g) hT θStar 1 1 a
  have hd0 := average_deltaVec_eq_zero (g := g) hT θStar 0 a
  have hd1 := average_deltaVec_eq_zero (g := g) hT θStar 1 a
  match i with
  | 0 =>
    have hexp : (fun t ↦ pseudoGradEst g p t (θStar + θTilde) 0) =
        fun t ↦ (((g.pseudogradient θStar 0 + scriptH g p θStar t 0 0 * θTilde 0) +
          scriptH g p θStar t 0 1 * θTilde 1) +
          ((g.h11₁ / p.a₁) * (θTilde 0) ^ 2 + (g.h22₁ / p.a₁) * (θTilde 1) ^ 2 +
            (2 * g.h12₁ / p.a₁) * θTilde 0 * θTilde 1) * Real.sin (p.ω₁ * t)) +
          deltaVec g p θStar t 0 := by
      funext t
      rw [pseudoGradEst_zero_expansion g p ha₁ θStar θTilde t]
      simp only [scriptH_00, scriptH_01, deltaVec_zero]
      ring
    rw [hexp]
    have i0 : IntervalIntegrable (fun _ : ℝ ↦ g.pseudogradient θStar 0) volume a (a + T) :=
      intervalIntegrable_const
    have i1 : IntervalIntegrable (fun t ↦ scriptH g p θStar t 0 0 * θTilde 0) volume a (a + T) :=
      ((contDiff_scriptH g p θStar 0 0).continuous.mul continuous_const).intervalIntegrable
        a (a + T)
    have i2 : IntervalIntegrable (fun t ↦ scriptH g p θStar t 0 1 * θTilde 1) volume a (a + T) :=
      ((contDiff_scriptH g p θStar 0 1).continuous.mul continuous_const).intervalIntegrable
        a (a + T)
    have i3 := intervalIntegrable_const_mul_sin
      ((g.h11₁ / p.a₁) * (θTilde 0) ^ 2 + (g.h22₁ / p.a₁) * (θTilde 1) ^ 2 +
        (2 * g.h12₁ / p.a₁) * θTilde 0 * θTilde 1) p.ω₁ a (a + T)
    have i4 : IntervalIntegrable (fun t ↦ deltaVec g p θStar t 0) volume a (a + T) :=
      (contDiff_deltaVec g p θStar 0).continuous.intervalIntegrable a (a + T)
    rw [integral_add (((i0.add i1).add i2).add i3) i4,
      integral_add ((i0.add i1).add i2) i3,
      integral_add (i0.add i1) i2,
      integral_add i0 i1,
      intervalIntegral.integral_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      integral_sin_period_eq_zero hw1 a]
    simp only [mul_zero, add_zero, smul_eq_mul, add_sub_cancel_left]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, DuopolyGame.hessian_00,
      DuopolyGame.hessian_01]
    have hd0' : ∫ t in a..(a + T), deltaVec g p θStar t 0 = 0 := by
      have := congrArg (T * ·) hd0
      field_simp [hTpos.ne'] at this
      linarith
    have hH00' : ∫ t in a..(a + T), scriptH g p θStar t 0 0 = T * g.h11₁ := by
      have := congrArg (T * ·) hH00
      simp only [DuopolyGame.hessian_00] at this
      field_simp [hTpos.ne'] at this
      linarith
    have hH01' : ∫ t in a..(a + T), scriptH g p θStar t 0 1 = T * g.h12₁ := by
      have := congrArg (T * ·) hH01
      simp only [DuopolyGame.hessian_01] at this
      field_simp [hTpos.ne'] at this
      linarith
    rw [hd0', hH00', hH01']
    field_simp [hTpos.ne']
    ring
  | 1 =>
    have hexp : (fun t ↦ pseudoGradEst g p t (θStar + θTilde) 1) =
        fun t ↦ (((g.pseudogradient θStar 1 + scriptH g p θStar t 1 0 * θTilde 0) +
          scriptH g p θStar t 1 1 * θTilde 1) +
          ((g.h11₂ / p.a₂) * (θTilde 0) ^ 2 + (g.h22₂ / p.a₂) * (θTilde 1) ^ 2 +
            (2 * g.h21₂ / p.a₂) * θTilde 0 * θTilde 1) * Real.sin (p.ω₂ * t)) +
          deltaVec g p θStar t 1 := by
      funext t
      rw [pseudoGradEst_one_expansion g p ha₂ θStar θTilde t]
      simp only [scriptH_10, scriptH_11, deltaVec_one]
      ring
    rw [hexp]
    have i0 : IntervalIntegrable (fun _ : ℝ ↦ g.pseudogradient θStar 1) volume a (a + T) :=
      intervalIntegrable_const
    have i1 : IntervalIntegrable (fun t ↦ scriptH g p θStar t 1 0 * θTilde 0) volume a (a + T) :=
      ((contDiff_scriptH g p θStar 1 0).continuous.mul continuous_const).intervalIntegrable
        a (a + T)
    have i2 : IntervalIntegrable (fun t ↦ scriptH g p θStar t 1 1 * θTilde 1) volume a (a + T) :=
      ((contDiff_scriptH g p θStar 1 1).continuous.mul continuous_const).intervalIntegrable
        a (a + T)
    have i3 := intervalIntegrable_const_mul_sin
      ((g.h11₂ / p.a₂) * (θTilde 0) ^ 2 + (g.h22₂ / p.a₂) * (θTilde 1) ^ 2 +
        (2 * g.h21₂ / p.a₂) * θTilde 0 * θTilde 1) p.ω₂ a (a + T)
    have i4 : IntervalIntegrable (fun t ↦ deltaVec g p θStar t 1) volume a (a + T) :=
      (contDiff_deltaVec g p θStar 1).continuous.intervalIntegrable a (a + T)
    rw [integral_add (((i0.add i1).add i2).add i3) i4,
      integral_add ((i0.add i1).add i2) i3,
      integral_add (i0.add i1) i2,
      integral_add i0 i1,
      intervalIntegral.integral_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      integral_sin_period_eq_zero hw2 a]
    simp only [mul_zero, add_zero, smul_eq_mul, add_sub_cancel_left]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, DuopolyGame.hessian_10,
      DuopolyGame.hessian_11]
    have hd1' : ∫ t in a..(a + T), deltaVec g p θStar t 1 = 0 := by
      have := congrArg (T * ·) hd1
      field_simp [hTpos.ne'] at this
      linarith
    have hH10' : ∫ t in a..(a + T), scriptH g p θStar t 1 0 = T * g.h21₂ := by
      have := congrArg (T * ·) hH10
      simp only [DuopolyGame.hessian_10] at this
      field_simp [hTpos.ne'] at this
      linarith
    have hH11' : ∫ t in a..(a + T), scriptH g p θStar t 1 1 = T * g.h22₂ := by
      have := congrArg (T * ·) hH11
      simp only [DuopolyGame.hessian_11] at this
      field_simp [hTpos.ne'] at this
      linarith
    rw [hd1', hH10', hH11']
    field_simp [hTpos.ne']
    ring

/-- Averaging the frozen-state augmented right-hand side of Section II-E over `[0, T]` yields
the average closed-loop vector field `(H K) *ᵥ η`. -/
theorem average_augmented_rhs_eq {g : DuopolyGame} {p : NESParams} {T : ℝ}
    (hT : HasCommonPeriod p T) (θStar θTilde η : Fin 2 → ℝ) (i : Fin 2) :
    (1 / T) * ∫ t in (0 : ℝ)..T,
      (((scriptH g p θStar t * gainMatrix p.K₁ p.K₂) *ᵥ η) i +
        (deriv (fun s ↦ scriptH g p θStar s i 0) t * θTilde 0 +
          deriv (fun s ↦ scriptH g p θStar s i 1) t * θTilde 1) +
        deriv (fun s ↦ deltaVec g p θStar s i) t) =
      ((g.hessian * gainMatrix p.K₁ p.K₂) *ᵥ η) i := by
  obtain ⟨hTpos, _, _, _, _, _, _, _⟩ := hasCommonPeriod_iff.mp hT
  have hH : ∀ j : Fin 2, ∫ t in (0 : ℝ)..T, scriptH g p θStar t i j = T * g.hessian i j := by
    intro j
    have h := average_scriptH_eq_hessian (g := g) hT θStar i j 0
    simp only [zero_add] at h
    have := congrArg (T * ·) h
    field_simp [hTpos.ne'] at this
    linarith
  have hdH : ∀ j : Fin 2, ∫ t in (0 : ℝ)..T, deriv (fun s ↦ scriptH g p θStar s i j) t = 0 := by
    intro j
    have h := average_deriv_scriptH_eq_zero (g := g) hT θStar i j 0
    simp only [zero_add] at h
    have := congrArg (T * ·) h
    field_simp [hTpos.ne'] at this
    linarith
  have hdD : ∫ t in (0 : ℝ)..T, deriv (fun s ↦ deltaVec g p θStar s i) t = 0 := by
    have h := average_deriv_deltaVec_eq_zero (g := g) hT θStar i 0
    simp only [zero_add] at h
    have := congrArg (T * ·) h
    field_simp [hTpos.ne'] at this
    linarith
  have hcdH := fun j ↦ contDiff_scriptH g p θStar i j
  have hcdD := contDiff_deltaVec g p θStar i
  have hfun : (fun t ↦ ((scriptH g p θStar t * gainMatrix p.K₁ p.K₂) *ᵥ η) i +
        (deriv (fun s ↦ scriptH g p θStar s i 0) t * θTilde 0 +
          deriv (fun s ↦ scriptH g p θStar s i 1) t * θTilde 1) +
        deriv (fun s ↦ deltaVec g p θStar s i) t) =
      fun t ↦ ((scriptH g p θStar t i 0 * (p.K₁ * η 0) +
        scriptH g p θStar t i 1 * (p.K₂ * η 1)) +
        (deriv (fun s ↦ scriptH g p θStar s i 0) t * θTilde 0 +
          deriv (fun s ↦ scriptH g p θStar s i 1) t * θTilde 1)) +
        deriv (fun s ↦ deltaVec g p θStar s i) t := by
    funext t
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, gainMatrix_00,
      gainMatrix_01, gainMatrix_10, gainMatrix_11]
    ring
  rw [hfun]
  have i1 : IntervalIntegrable (fun t ↦ scriptH g p θStar t i 0 * (p.K₁ * η 0)) volume 0 T :=
    ((hcdH 0).continuous.mul continuous_const).intervalIntegrable 0 T
  have i2 : IntervalIntegrable (fun t ↦ scriptH g p θStar t i 1 * (p.K₂ * η 1)) volume 0 T :=
    ((hcdH 1).continuous.mul continuous_const).intervalIntegrable 0 T
  have i3 : IntervalIntegrable (fun t ↦ deriv (fun s ↦ scriptH g p θStar s i 0) t * θTilde 0)
      volume 0 T :=
    (((hcdH 0).continuous_deriv le_rfl).mul continuous_const).intervalIntegrable 0 T
  have i4 : IntervalIntegrable (fun t ↦ deriv (fun s ↦ scriptH g p θStar s i 1) t * θTilde 1)
      volume 0 T :=
    (((hcdH 1).continuous_deriv le_rfl).mul continuous_const).intervalIntegrable 0 T
  have i5 : IntervalIntegrable (fun t ↦ deriv (fun s ↦ deltaVec g p θStar s i) t) volume 0 T :=
    (hcdD.continuous_deriv le_rfl).intervalIntegrable 0 T
  rw [integral_add ((i1.add i2).add (i3.add i4)) i5,
    integral_add (i1.add i2) (i3.add i4),
    integral_add i1 i2, integral_add i3 i4,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    hH 0, hH 1, hdH 0, hdH 1, hdD]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, gainMatrix_00,
    gainMatrix_01, gainMatrix_10, gainMatrix_11, zero_mul, add_zero]
  field_simp [hTpos.ne']
  ring

/-! ## 4. Exact Time-Scaling Chain Rule (Erratum 2) -/

/-- Exact chain rule for time-scaling `t̄ = ω t`: `(d/dt̄) f(t̄ / ω) = (1 / ω) f'(t̄ / ω)`. -/
theorem deriv_comp_div_omega {f : ℝ → ℝ} {ω tBar : ℝ}
    (hf : DifferentiableAt ℝ f (tBar / ω)) :
    deriv (fun s ↦ f (s / ω)) tBar = (1 / ω) * deriv f (tBar / ω) := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s / ω) (1 / ω) tBar := (hasDerivAt_id tBar).div_const ω
  have h2 : HasDerivAt (fun s ↦ f (s / ω)) (deriv f (tBar / ω) * (1 / ω)) tBar :=
    hf.hasDerivAt.comp tBar h1
  rw [h2.deriv, mul_comm]

/-- For an oscillatory signal `f(t) = sin(ω₁' ω t)`, its scaled version `f_sc(t̄) = sin(ω₁' t̄)`
satisfies `(1 / ω) f'(t̄ / ω) = f_sc'(t̄)` (with coefficient `1`, not `1 / ω`), illustrating the
missing `ω` chain-rule factor in Section II-D. -/
theorem timeScaled_chain_rule_discrepancy (ω₁' ω tBar : ℝ) (hω : ω ≠ 0) :
    (1 / ω) * deriv (fun t ↦ Real.sin (ω₁' * ω * t)) (tBar / ω) =
      deriv (fun s ↦ Real.sin (ω₁' * s)) tBar := by
  have h1 : HasDerivAt (fun t ↦ Real.sin (ω₁' * ω * t))
      (Real.cos (ω₁' * ω * (tBar / ω)) * (ω₁' * ω)) (tBar / ω) := by
    have ha : HasDerivAt (fun t : ℝ ↦ ω₁' * ω * t) (ω₁' * ω) (tBar / ω) := by
      simpa using (hasDerivAt_id (tBar / ω)).const_mul (ω₁' * ω)
    exact (Real.hasDerivAt_sin _).comp (tBar / ω) ha
  have h2 : HasDerivAt (fun s ↦ Real.sin (ω₁' * s)) (Real.cos (ω₁' * tBar) * ω₁') tBar := by
    have ha : HasDerivAt (fun s : ℝ ↦ ω₁' * s) ω₁' tBar := by
      simpa using (hasDerivAt_id tBar).const_mul ω₁'
    exact (Real.hasDerivAt_sin _).comp tBar ha
  rw [h1.deriv, h2.deriv]
  have harg : ω₁' * ω * (tBar / ω) = ω₁' * tBar := by field_simp [hω]
  rw [harg]
  field_simp [hω]

/-! ## 5. Counterexamples to Verbatim Printed Expansion Formulas (Erratum 1) -/

/-- Verbatim printed formula for `ℋ₁₁(t)` from Section II-A (lines 279–282), containing `+`
instead of `-` before `cos((ω₁ + ω₂) t)`. -/
noncomputable def scriptH11Printed (g : DuopolyGame) (p : NESParams) (θStar : Fin 2 → ℝ)
    (t : ℝ) : ℝ :=
  g.h11₁ - g.h11₁ * Real.cos (2 * p.ω₁ * t) +
    (2 / p.a₁) * (g.lin1₁ + g.h11₁ * θStar 0 + g.h12₁ * θStar 1) * Real.sin (p.ω₁ * t) +
    (g.h12₁ * p.a₂ / p.a₁) * (Real.cos ((p.ω₁ - p.ω₂) * t) + Real.cos ((p.ω₁ + p.ω₂) * t))

/-- Definitional unfolding of `scriptH11Printed`. -/
theorem scriptH11Printed_def (g : DuopolyGame) (p : NESParams) (θStar : Fin 2 → ℝ) (t : ℝ) :
    scriptH11Printed g p θStar t =
      g.h11₁ - g.h11₁ * Real.cos (2 * p.ω₁ * t) +
      (2 / p.a₁) * (g.lin1₁ + g.h11₁ * θStar 0 + g.h12₁ * θStar 1) * Real.sin (p.ω₁ * t) +
      (g.h12₁ * p.a₂ / p.a₁) *
        (Real.cos ((p.ω₁ - p.ω₂) * t) + Real.cos ((p.ω₁ + p.ω₂) * t)) := by rfl

/-- Verbatim printed formula for `δ₁(t)` from Section II-A (lines 306–318), retaining the
printed cosine harmonics in place of sine harmonics. -/
noncomputable def delta1Printed (g : DuopolyGame) (p : NESParams) (θStar : Fin 2 → ℝ)
    (t : ℝ) : ℝ :=
  (g.h11₁ * p.a₁ / 2) * Real.sin (p.ω₁ * t) +
    (g.h11₁ * p.a₁ / 4) * Real.cos (p.ω₁ * t) +
    (g.h11₁ * p.a₁ / 4) * Real.cos (3 * p.ω₁ * t) +
    (g.h22₁ * p.a₂ ^ 2 / (2 * p.a₁)) * Real.sin (p.ω₁ * t) -
    (g.h22₁ * p.a₂ ^ 2 / (2 * p.a₁)) * Real.cos ((p.ω₁ - 2 * p.ω₂) * t) +
    (g.h22₁ * p.a₂ ^ 2 / (2 * p.a₁)) * Real.cos ((p.ω₁ + 2 * p.ω₂) * t) +
    (2 * g.h12₁ * θStar 0 * θStar 1 / p.a₁) * Real.sin (p.ω₁ * t) -
    g.lin1₁ * Real.cos (2 * p.ω₁ * t) +
    (p.a₂ * g.lin2₁ / p.a₁) * (Real.cos ((p.ω₁ - p.ω₂) * t) + Real.cos ((p.ω₁ + p.ω₂) * t)) -
    g.h11₁ * θStar 0 * Real.cos (2 * p.ω₁ * t) +
    (g.h12₁ * p.a₂ * θStar 0 / p.a₁) *
      (Real.cos ((p.ω₁ - p.ω₂) * t) + Real.cos ((p.ω₁ + p.ω₂) * t)) -
    g.h12₁ * θStar 1 * Real.cos (2 * p.ω₁ * t) +
    (g.h22₁ * p.a₂ * θStar 1 / p.a₁) *
      (Real.cos ((p.ω₁ - p.ω₂) * t) - Real.cos ((p.ω₁ + p.ω₂) * t)) +
    (2 * g.c₁ / p.a₁ + 2 * g.lin1₁ * θStar 0 / p.a₁ + 2 * g.lin2₁ * θStar 1 / p.a₁ +
      g.h11₁ * (θStar 0) ^ 2 / p.a₁ + g.h22₁ * (θStar 1) ^ 2 / p.a₁) * Real.sin (p.ω₁ * t) +
    (g.h12₁ * p.a₂ / 2) * Real.cos (p.ω₂ * t) -
    (g.h12₁ * p.a₂ / 2) * Real.cos ((2 * p.ω₁ - p.ω₂) * t) +
    (g.h12₁ * p.a₂ / 2) * Real.cos (p.ω₂ * t) +
    (g.h12₁ * p.a₂ / 2) * Real.cos ((2 * p.ω₁ + p.ω₂) * t)

/-- Definitional unfolding of `delta1Printed`. -/
theorem delta1Printed_def (g : DuopolyGame) (p : NESParams) (θStar : Fin 2 → ℝ) (t : ℝ) :
    delta1Printed g p θStar t =
      (g.h11₁ * p.a₁ / 2) * Real.sin (p.ω₁ * t) +
      (g.h11₁ * p.a₁ / 4) * Real.cos (p.ω₁ * t) +
      (g.h11₁ * p.a₁ / 4) * Real.cos (3 * p.ω₁ * t) +
      (g.h22₁ * p.a₂ ^ 2 / (2 * p.a₁)) * Real.sin (p.ω₁ * t) -
      (g.h22₁ * p.a₂ ^ 2 / (2 * p.a₁)) * Real.cos ((p.ω₁ - 2 * p.ω₂) * t) +
      (g.h22₁ * p.a₂ ^ 2 / (2 * p.a₁)) * Real.cos ((p.ω₁ + 2 * p.ω₂) * t) +
      (2 * g.h12₁ * θStar 0 * θStar 1 / p.a₁) * Real.sin (p.ω₁ * t) -
      g.lin1₁ * Real.cos (2 * p.ω₁ * t) +
      (p.a₂ * g.lin2₁ / p.a₁) * (Real.cos ((p.ω₁ - p.ω₂) * t) + Real.cos ((p.ω₁ + p.ω₂) * t)) -
      g.h11₁ * θStar 0 * Real.cos (2 * p.ω₁ * t) +
      (g.h12₁ * p.a₂ * θStar 0 / p.a₁) *
        (Real.cos ((p.ω₁ - p.ω₂) * t) + Real.cos ((p.ω₁ + p.ω₂) * t)) -
      g.h12₁ * θStar 1 * Real.cos (2 * p.ω₁ * t) +
      (g.h22₁ * p.a₂ * θStar 1 / p.a₁) *
        (Real.cos ((p.ω₁ - p.ω₂) * t) - Real.cos ((p.ω₁ + p.ω₂) * t)) +
      (2 * g.c₁ / p.a₁ + 2 * g.lin1₁ * θStar 0 / p.a₁ + 2 * g.lin2₁ * θStar 1 / p.a₁ +
        g.h11₁ * (θStar 0) ^ 2 / p.a₁ + g.h22₁ * (θStar 1) ^ 2 / p.a₁) * Real.sin (p.ω₁ * t) +
      (g.h12₁ * p.a₂ / 2) * Real.cos (p.ω₂ * t) -
      (g.h12₁ * p.a₂ / 2) * Real.cos ((2 * p.ω₁ - p.ω₂) * t) +
      (g.h12₁ * p.a₂ / 2) * Real.cos (p.ω₂ * t) +
      (g.h12₁ * p.a₂ / 2) * Real.cos ((2 * p.ω₁ + p.ω₂) * t) := by rfl

private lemma erratum1_witness_props :
    let g : DuopolyGame := ⟨-2, 0, 1, 0, 0, 0, 0, -2, 1, 0, 0, 0⟩
    let p : NESParams := ⟨1, 1, 1, 1, 2, 1, 1⟩
    g.IsStrictlyConcaveSelf ∧ Assumption1 g p.K₁ p.K₂ ∧ g.h22₁ = 0 ∧ g.h11₂ = 0 ∧
      0 < p.a₁ ∧ 0 < p.a₂ ∧ 0 < p.ω ∧ HasCommonPeriod p (2 * Real.pi) ∧
      g.nashEquilibrium = 0 := by
  intro g p
  have hconc : g.IsStrictlyConcaveSelf :=
    DuopolyGame.isStrictlyConcaveSelf_iff.mpr ⟨by norm_num [g], by norm_num [g]⟩
  have hA1 : Assumption1 g p.K₁ p.K₂ := by
    rw [assumption1_iff, Matrix.isStrictlyRowDiagDominant_iff_rowDomMargin_pos]
    refine ⟨fun i ↦ ?_, ?_, ?_⟩
    · match i with
      | 0 => rw [← alpha1_def, alpha1_eq]; norm_num [g, p]
      | 1 => rw [← alpha2_def, alpha2_eq]; norm_num [g, p]
    · simp [g, p]
    · simp [g, p]
  have hT : HasCommonPeriod p (2 * Real.pi) := by
    refine hasCommonPeriod_iff.mpr ⟨by positivity, 1, 2, by norm_num, by norm_num, by norm_num,
      ?_, ?_⟩
    · simp [p]
    · simp [p]; ring
  have hNE : g.nashEquilibrium = 0 := by
    have hpg : g.pseudogradient 0 = 0 := by
      ext i
      match i with
      | 0 => simp [g]
      | 1 => simp [g]
    have his : GameTheory.IsNashEquilibrium g.payoff 0 :=
      (isNashEquilibrium_iff_pseudogradient_eq_zero hconc 0).mpr hpg
    exact (eq_nashEquilibrium_of_isNashEquilibrium hconc hA1.isUnit_hessian his).symm
  exact ⟨hconc, hA1, rfl, rfl, by norm_num [p], by norm_num [p], by norm_num [p], hT, hNE⟩

/-- Counterexample showing `scriptH11Printed ≠ scriptH11` under all standing assumptions of the
paper (strict self-concavity, Assumption 1, `H₂₂¹ = H₁₁² = 0`, positive amplitudes and frequency,
common period `T`, and `θ* = g.nashEquilibrium`). -/
theorem exists_scriptH11Printed_ne_exact :
    ∃ (g : DuopolyGame) (p : NESParams) (T : ℝ) (θStar : Fin 2 → ℝ) (t : ℝ),
      g.IsStrictlyConcaveSelf ∧ Assumption1 g p.K₁ p.K₂ ∧ g.h22₁ = 0 ∧ g.h11₂ = 0 ∧
      0 < p.a₁ ∧ 0 < p.a₂ ∧ 0 < p.ω ∧ HasCommonPeriod p T ∧ θStar = g.nashEquilibrium ∧
      scriptH11Printed g p θStar t ≠ scriptH11 g p θStar t := by
  let g : DuopolyGame := ⟨-2, 0, 1, 0, 0, 0, 0, -2, 1, 0, 0, 0⟩
  let p : NESParams := ⟨1, 1, 1, 1, 2, 1, 1⟩
  obtain ⟨hconc, hA1, hh22, hh11, ha1, ha2, hω, hT, hNE⟩ := erratum1_witness_props
  refine ⟨g, p, 2 * Real.pi, g.nashEquilibrium, 0, hconc, hA1, hh22, hh11, ha1, ha2, hω, hT,
    rfl, ?_⟩
  rw [hNE, scriptH11Printed_def, scriptH11_def]
  simp [g, p]

/-- Counterexample showing the printed `delta1Printed` has nonzero period mean (`-1/2 ≠ 0`) under
all standing assumptions of the paper (strict self-concavity, Assumption 1, `H₂₂¹ = H₁₁² = 0`,
`ω₂ = 2 ω₁`, `HasCommonPeriod p (2π)`, and `g.nashEquilibrium = 0`), whereas the exact `delta1`
has mean `0`. -/
theorem exists_delta1Printed_nonzero_mean :
    ∃ (g : DuopolyGame) (p : NESParams) (T : ℝ),
      g.IsStrictlyConcaveSelf ∧ Assumption1 g p.K₁ p.K₂ ∧ g.h22₁ = 0 ∧ g.h11₂ = 0 ∧
      0 < p.a₁ ∧ 0 < p.a₂ ∧ 0 < p.ω ∧ HasCommonPeriod p T ∧ g.nashEquilibrium = 0 ∧
      (1 / T) * ∫ t in (0 : ℝ)..T, delta1Printed g p g.nashEquilibrium t ≠ 0 ∧
      (1 / T) * ∫ t in (0 : ℝ)..T, delta1 g p g.nashEquilibrium t = 0 := by
  let g : DuopolyGame := ⟨-2, 0, 1, 0, 0, 0, 0, -2, 1, 0, 0, 0⟩
  let p : NESParams := ⟨1, 1, 1, 1, 2, 1, 1⟩
  obtain ⟨hconc, hA1, hh22, hh11, ha1, ha2, hω, hT, hNE⟩ := erratum1_witness_props
  refine ⟨g, p, 2 * Real.pi, hconc, hA1, hh22, hh11, ha1, ha2, hω, hT, hNE, ?_, ?_⟩
  · rw [hNE]
    have hfun : (fun t ↦ delta1Printed g p 0 t) =
        fun t ↦ (((((-(1 : ℝ) * Real.sin (1 * t) - (1 / 2 : ℝ) * Real.cos (1 * t)) -
          (1 / 2 : ℝ) * Real.cos (3 * t)) + (1 : ℝ) * Real.cos (2 * t)) +
          (1 / 2 : ℝ) * Real.cos (4 * t)) - (1 / 2 : ℝ)) := by
      funext t
      rw [delta1Printed_def]
      simp only [g, p, NESParams.ω₁_apply, NESParams.ω₂_apply, Pi.zero_apply]
      have h0 : (2 * (1 * 1 : ℝ) - 2 * 1) * t = 0 := by ring
      have h4 : (2 * (1 * 1 : ℝ) + 2 * 1) * t = 4 * t := by ring
      have h1 : (1 * 1 : ℝ) * t = 1 * t := by ring
      have h2 : (2 * 1 : ℝ) * t = 2 * t := by ring
      have h3 : 3 * (1 * 1 : ℝ) * t = 3 * t := by ring
      rw [h0, h4, h1, h2, h3, Real.cos_zero]
      ring
    rw [hfun]
    have i0 := intervalIntegrable_const_mul_sin (-(1 : ℝ)) 1 0 (2 * Real.pi)
    have i1 := intervalIntegrable_const_mul_cos (1 / 2 : ℝ) 1 0 (2 * Real.pi)
    have i2 := intervalIntegrable_const_mul_cos (1 / 2 : ℝ) 3 0 (2 * Real.pi)
    have i3 := intervalIntegrable_const_mul_cos (1 : ℝ) 2 0 (2 * Real.pi)
    have i4 := intervalIntegrable_const_mul_cos (1 / 2 : ℝ) 4 0 (2 * Real.pi)
    have i5 := intervalIntegrable_const (c := (1 / 2 : ℝ)) (a := 0) (b := 2 * Real.pi) (μ := volume)
    have hs1 : ∫ t in (0 : ℝ)..(2 * Real.pi), Real.sin (1 * t) = 0 := by
      simp
    have hc1 : ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos (1 * t) = 0 := by
      simp
    have hc3 : ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos (3 * t) = 0 := by
      simpa using integral_cos_period_eq_zero (α := 3) (T := 2 * Real.pi) (m := 3)
        (by push_cast; ring) (by norm_num) 0
    have hc2 : ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * t) = 0 := by
      simpa using integral_cos_period_eq_zero (α := 2) (T := 2 * Real.pi) (m := 2)
        (by push_cast; ring) (by norm_num) 0
    have hc4 : ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos (4 * t) = 0 := by
      simpa using integral_cos_period_eq_zero (α := 4) (T := 2 * Real.pi) (m := 4)
        (by push_cast; ring) (by norm_num) 0
    rw [integral_sub ((((i0.sub i1).sub i2).add i3).add i4) i5,
      integral_add (((i0.sub i1).sub i2).add i3) i4,
      integral_add ((i0.sub i1).sub i2) i3,
      integral_sub (i0.sub i1) i2,
      integral_sub i0 i1,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      hs1, hc1, hc3, hc2, hc4]
    simp only [mul_zero, sub_zero, add_zero, zero_sub, smul_eq_mul]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    norm_num
  · rw [hNE]
    have h := average_deltaVec_eq_zero (g := g) hT 0 0 0
    simpa [deltaVec_zero] using h

end

end Papers.arxiv_2405_15762
