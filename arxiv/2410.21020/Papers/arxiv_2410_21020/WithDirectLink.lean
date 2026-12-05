module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Büşra Demirkol, Oğuz Kucur, "Performance of
   User-Assisted Nonlinear Energy Harvesting NOMA Network with Alamouti/MRC", arXiv:2410.21020
   (v1), https://arxiv.org/abs/2410.21020v1. Original preprint copyright (c) 2024 IEEE,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_21020.Thresholds

/-!
# Exact Outage Probability With Direct Link (`U_1`)

Formalizes Section III.B.1 (`OP Analysis`, Eqs. (6)–(10), lines 178–220) of Demirkol and Kucur
(`arXiv:2410.21020v1`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
* Exact outage probability components `chi1Integral` (`χ₁`), `chi2X21Integral` (`X_{21}`),
  `chi2` (`χ₂`), `chi3` (`χ₃`), `chi4` (`χ₄`), and total outage probability `outageProbU1DLExact`
  (`P₁ = χ₁ + χ₂ + χ₃ + χ₄`), together with the probability-measure identity
  `outageProbU1DL_eq_exact`;
* Characterization of `χ₁`: `chi1Integral_eq_zero_of_beta1_le_tau1` when `β₁ ≤ τ₁`, and strict
  positivity `chi1Integral_pos_of_tau1_lt_beta1` when `τ₁ < β₁`;
* Closed-form upper incomplete Gamma series `chi2X21Series` and exact equality
  `chi2X21Integral_eq_series` (repaired Eqs. (9)–(10)).

## Main declarations

* `chi1Integral`, `chi2X21Integral`, `chi2X21Series`, `chi2`, `chi3`, `chi4`, `outageProbU1DLExact`
* `chi1Integral_eq_zero_of_beta1_le_tau1`, `chi1Integral_pos_of_tau1_lt_beta1`
* `outageProbU1DL_eq_exact`, `chi2X21Integral_eq_series`

## Source correspondence

* `Manuscript_ArXiv.tex` (`arXiv:2410.21020v1`), Section III.B.1
  (`OP Analysis`, Eqs. (6)–(10), lines 178–220).

## Formalization Notes

* Line 194 claims `β₁ < β₂*` always so `χ₁ = 0`; in fact `χ₁` integrates over `(τ₃*, β₁)` and
  satisfies `χ₁ > 0` whenever `τ₁ < β₁` (`chi1Integral_pos_of_tau1_lt_beta1`), while `χ₂`
  (Eq. (8), line 200) requires `β₃* = max(β₁, β₂)` rather than `β₂*`.
* Eq. (9) (`\label{Equation18}`, line 207) prints `F_{‖h_0‖_F^2}(θ_1)` and `e^{2m/(a_2 P_S Ω_1)}`
  instead of `F_{‖h_1‖_F^2}(θ_1)` and `exp(2 m σ² / (a_2 P_S Ω_1))`.
* Line 220 prints `χ₃ = F(τ₂*) - F(θ₁)` and `χ₄ = (F(β₃) - F(β₂)) F(θ₁)` instead of
  `F(τ₂*) F(θ₁)` and `max 0 (F(β₂) - F(β₁)) F(θ₁)`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix Topology Interval

namespace Papers.arxiv_2410_21020

/-! ### Exact outage probability definitions with direct link -/

/-- Linear-EH decoding-success component `χ₁` of `U_1`'s outage probability (Eq. (7), with
repaired lower integration limit `τ₃* = max 0 τ₁`). -/
def chi1Integral (m N : ℕ) (Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ) : ℝ :=
  let t3 := tau3Star a1 a2 ρ η ϖ σSI2 σ2 P_S γth1
  let b1 := beta1 η ρ ϖ σSI2 P_S P_th
  let th1 := theta1 a1 a2 σ2 P_S γth1
  if t3 < b1 then
    ∫ x in t3..b1,
      gammaPDFReal ((2 * m : ℕ) : ℝ) (m / Ω2) x *
        ∫ y in (0 : ℝ)..th1,
          gammaPDFReal ((2 * m * N : ℕ) : ℝ) (m / Ω1) y *
            gammaCDF ((m * N : ℕ) : ℝ) (m / Ω0)
              ((γth1 - sinr11 a1 a2 σ2 P_S y) / (phi2 η ρ ϖ σSI2 σ2 * P_S * x))
  else
    0

/-- Auxiliary inner integral `X_{21}` in `χ₂` (Eq. (8)). -/
def chi2X21Integral (m N : ℕ) (Ω1 Ω0 a1 a2 η σ2 P_S P_th γth1 : ℝ) : ℝ :=
  let th1 := theta1 a1 a2 σ2 P_S γth1
  ∫ y in (0 : ℝ)..th1,
    gammaPDFReal ((2 * m * N : ℕ) : ℝ) (m / Ω1) y *
      gammaCDF ((m * N : ℕ) : ℝ) (m / Ω0)
        (σ2 / (η * P_th) * (γth1 - sinr11 a1 a2 σ2 P_S y))

/-- Repaired closed-form incomplete-Gamma series for `X_{21}` (Eqs. (9)–(10),
`\label{Equation18}`–`\label{Equation19}`). -/
def chi2X21Series (m N : ℕ) (Ω1 Ω0 a1 a2 η σ2 P_S P_th γth1 : ℝ) : ℝ :=
  let th1 := theta1 a1 a2 σ2 P_S γth1
  let lam2 := m * σ2 ^ 2 * a1 / (η * P_th * Ω0 * a2)
  let eps1 := 1 / σ2
  let eps2 := 1 / (a2 * (P_S / 2) * th1 + σ2)
  gammaCDF ((2 * m * N : ℕ) : ℝ) (m / Ω1) th1 -
    ((2 * m / (a2 * P_S * Ω1)) ^ (2 * m * N) / Real.Gamma ((2 * m * N : ℕ) : ℝ)) *
      Real.exp (2 * m * σ2 / (a2 * P_S * Ω1)) *
      Real.exp (-(m * σ2 * (γth1 - a1 / a2) / (η * P_th * Ω0))) *
      ∑ n ∈ Finset.range (m * N), ∑ k ∈ Finset.range (n + 1),
        ∑ t ∈ Finset.range (2 * m * N), ∑' p : ℕ,
          (n.choose k : ℝ) * ((2 * m * N - 1).choose t : ℝ) *
            ((-σ2) ^ (2 * m * N - 1 - t) * (-1 : ℝ) ^ p /
              ((n.factorial : ℝ) * (p.factorial : ℝ))) *
            (m * σ2 / (η * P_th * Ω0)) ^ n *
            (2 * m / (a2 * P_S * Ω1)) ^ p *
            (γth1 - a1 / a2) ^ (n - k) *
            (a1 * σ2 / a2) ^ k *
            (lam2 ^ (-((k : ℝ) - (t : ℝ) - (p : ℝ) - 1)) *
              (Real.upperIncompleteGamma ((k : ℝ) - (t : ℝ) - (p : ℝ) - 1) (lam2 * eps2) -
                Real.upperIncompleteGamma ((k : ℝ) - (t : ℝ) - (p : ℝ) - 1) (lam2 * eps1)))

/-- Saturated-EH decoding-success component `χ₂` of `U_1`'s outage probability (Eq. (8)). -/
def chi2 (m N : ℕ) (Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ) : ℝ :=
  (1 - gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2)
      (beta3Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1)) *
    chi2X21Integral m N Ω1 Ω0 a1 a2 η σ2 P_S P_th γth1

/-- Linear-EH decoding-failure component `χ₃` of `U_1`'s outage probability. -/
def chi3 (m N : ℕ) (Ω2 Ω1 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ) : ℝ :=
  gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2) (tau2Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1) *
    gammaCDF ((2 * m * N : ℕ) : ℝ) (m / Ω1) (theta1 a1 a2 σ2 P_S γth1)

/-- Saturated-EH decoding-failure component `χ₄` of `U_1`'s outage probability. -/
def chi4 (m N : ℕ) (Ω2 Ω1 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ) : ℝ :=
  max 0 (gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2) (beta2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1) -
      gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2) (beta1 η ρ ϖ σSI2 P_S P_th)) *
    gammaCDF ((2 * m * N : ℕ) : ℝ) (m / Ω1) (theta1 a1 a2 σ2 P_S γth1)

/-- Exact outage probability `P_1 = χ₁ + χ₂ + χ₃ + χ₄` of `U_1` with direct link (Eq. (6)). -/
def outageProbU1DLExact (m N : ℕ) (Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ) : ℝ :=
  chi1Integral m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 +
    chi2 m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 +
    chi3 m N Ω2 Ω1 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 +
    chi4 m N Ω2 Ω1 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1

theorem chi1Integral_def (m N : ℕ) (Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ) :
    chi1Integral m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 =
      let t3 := tau3Star a1 a2 ρ η ϖ σSI2 σ2 P_S γth1
      let b1 := beta1 η ρ ϖ σSI2 P_S P_th
      let th1 := theta1 a1 a2 σ2 P_S γth1
      if t3 < b1 then
        ∫ x in t3..b1,
          gammaPDFReal ((2 * m : ℕ) : ℝ) (m / Ω2) x *
            ∫ y in (0 : ℝ)..th1,
              gammaPDFReal ((2 * m * N : ℕ) : ℝ) (m / Ω1) y *
                gammaCDF ((m * N : ℕ) : ℝ) (m / Ω0)
                  ((γth1 - sinr11 a1 a2 σ2 P_S y) / (phi2 η ρ ϖ σSI2 σ2 * P_S * x))
      else
        0 := by rfl

theorem chi2X21Integral_def (m N : ℕ) (Ω1 Ω0 a1 a2 η σ2 P_S P_th γth1 : ℝ) :
    chi2X21Integral m N Ω1 Ω0 a1 a2 η σ2 P_S P_th γth1 =
      let th1 := theta1 a1 a2 σ2 P_S γth1
      ∫ y in (0 : ℝ)..th1,
        gammaPDFReal ((2 * m * N : ℕ) : ℝ) (m / Ω1) y *
          gammaCDF ((m * N : ℕ) : ℝ) (m / Ω0)
            (σ2 / (η * P_th) * (γth1 - sinr11 a1 a2 σ2 P_S y)) := by rfl

theorem chi2X21Series_def (m N : ℕ) (Ω1 Ω0 a1 a2 η σ2 P_S P_th γth1 : ℝ) :
    chi2X21Series m N Ω1 Ω0 a1 a2 η σ2 P_S P_th γth1 =
      let th1 := theta1 a1 a2 σ2 P_S γth1
      let lam2 := m * σ2 ^ 2 * a1 / (η * P_th * Ω0 * a2)
      let eps1 := 1 / σ2
      let eps2 := 1 / (a2 * (P_S / 2) * th1 + σ2)
      gammaCDF ((2 * m * N : ℕ) : ℝ) (m / Ω1) th1 -
        ((2 * m / (a2 * P_S * Ω1)) ^ (2 * m * N) / Real.Gamma ((2 * m * N : ℕ) : ℝ)) *
          Real.exp (2 * m * σ2 / (a2 * P_S * Ω1)) *
          Real.exp (-(m * σ2 * (γth1 - a1 / a2) / (η * P_th * Ω0))) *
          ∑ n ∈ Finset.range (m * N), ∑ k ∈ Finset.range (n + 1),
            ∑ t ∈ Finset.range (2 * m * N), ∑' p : ℕ,
              (n.choose k : ℝ) * ((2 * m * N - 1).choose t : ℝ) *
                ((-σ2) ^ (2 * m * N - 1 - t) * (-1 : ℝ) ^ p /
                  ((n.factorial : ℝ) * (p.factorial : ℝ))) *
                (m * σ2 / (η * P_th * Ω0)) ^ n *
                (2 * m / (a2 * P_S * Ω1)) ^ p *
                (γth1 - a1 / a2) ^ (n - k) *
                (a1 * σ2 / a2) ^ k *
                (lam2 ^ (-((k : ℝ) - (t : ℝ) - (p : ℝ) - 1)) *
                  (Real.upperIncompleteGamma ((k : ℝ) - (t : ℝ) - (p : ℝ) - 1) (lam2 * eps2) -
                    Real.upperIncompleteGamma ((k : ℝ) - (t : ℝ) - (p : ℝ) - 1)
                      (lam2 * eps1))) := by rfl

theorem chi2_def (m N : ℕ) (Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ) :
    chi2 m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 =
      (1 - gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2)
          (beta3Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1)) *
        chi2X21Integral m N Ω1 Ω0 a1 a2 η σ2 P_S P_th γth1 := by rfl

theorem chi3_def (m N : ℕ) (Ω2 Ω1 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ) :
    chi3 m N Ω2 Ω1 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 =
      gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2) (tau2Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1) *
        gammaCDF ((2 * m * N : ℕ) : ℝ) (m / Ω1) (theta1 a1 a2 σ2 P_S γth1) := by rfl

theorem chi4_def (m N : ℕ) (Ω2 Ω1 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ) :
    chi4 m N Ω2 Ω1 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 =
      max 0 (gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2) (beta2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1) -
          gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2) (beta1 η ρ ϖ σSI2 P_S P_th)) *
        gammaCDF ((2 * m * N : ℕ) : ℝ) (m / Ω1) (theta1 a1 a2 σ2 P_S γth1) := by rfl

theorem outageProbU1DLExact_def (m N : ℕ) (Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ) :
    outageProbU1DLExact m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 =
      chi1Integral m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 +
        chi2 m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 +
        chi3 m N Ω2 Ω1 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 +
        chi4 m N Ω2 Ω1 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 := by rfl

/-! ### Basic properties of `χ₁`, `X_{21}`, and `outageProbU1DLExact` -/

private lemma sinr11_le_gamma1_of_le_theta1 {a1 a2 σ2 P_S γth1 y : ℝ}
    (ha2 : 0 ≤ a2) (hσ2 : 0 < σ2) (hPS : 0 < P_S) (ha : a2 * γth1 < a1)
    (hy0 : 0 ≤ y) (hy : y ≤ theta1 a1 a2 σ2 P_S γth1) :
    sinr11 a1 a2 σ2 P_S y ≤ γth1 := by
  have hden : 0 < a2 * (P_S / 2) * y + σ2 := by positivity
  rw [sinr11_def, div_le_iff₀ hden]
  rw [theta1_def, le_div_iff₀ (mul_pos (div_pos hPS hσ2) (sub_pos.mpr ha))] at hy
  have hdiv : (P_S / σ2) * (a1 - a2 * γth1) * y ≤ 2 * γth1 := by linarith
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hσ2] at hdiv
  linarith

private lemma sinr11_lt_gamma1_of_lt_theta1 {a1 a2 σ2 P_S γth1 y : ℝ}
    (ha2 : 0 ≤ a2) (hσ2 : 0 < σ2) (hPS : 0 < P_S) (ha : a2 * γth1 < a1)
    (hy0 : 0 ≤ y) (hy : y < theta1 a1 a2 σ2 P_S γth1) :
    sinr11 a1 a2 σ2 P_S y < γth1 :=
  (sinr11_lt_iff ha2 hσ2 hPS ha hy0).mpr hy

private lemma continuousOn_sinr11 {a1 a2 σ2 P_S : ℝ} (ha2 : 0 ≤ a2) (hσ2 : 0 < σ2)
    (hPS : 0 < P_S) :
    ContinuousOn (sinr11 a1 a2 σ2 P_S) (Ici 0) := by
  have heq : sinr11 a1 a2 σ2 P_S = fun y ↦ a1 * (P_S / 2) * y / (a2 * (P_S / 2) * y + σ2) := by
    ext y; rw [sinr11_def]
  rw [heq]
  intro y hy
  have hy0 : 0 ≤ y := hy
  have hden : a2 * (P_S / 2) * y + σ2 ≠ 0 := by positivity
  fun_prop (disch := assumption)

/-- When `β₁ ≤ τ₁`, `χ₁ = 0`. -/
theorem chi1Integral_eq_zero_of_beta1_le_tau1 {m N : ℕ}
    {Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ}
    (hb : beta1 η ρ ϖ σSI2 P_S P_th ≤ tau1 a1 a2 ρ η ϖ σSI2 σ2 P_S γth1) :
    chi1Integral m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 = 0 := by
  rw [chi1Integral_def]
  dsimp only
  have hnot : ¬ (tau3Star a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 < beta1 η ρ ϖ σSI2 P_S P_th) := by
    rw [tau3Star_def, not_lt]
    exact hb.trans (le_max_right _ _)
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot

private lemma intervalIntegrable_gammaPDFReal_mul {k r a b C : ℝ}
    (hk : 0 < k) (hr : 0 < r) (hab : a ≤ b) {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioc a b)))
    (hg_bound : ∀ x ∈ Ioc a b, 0 ≤ g x ∧ g x ≤ C) :
    IntervalIntegrable (fun x ↦ gammaPDFReal k r x * g x) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have haes : AEStronglyMeasurable (fun x ↦ gammaPDFReal k r x * g x)
      (volume.restrict (Ioc a b)) :=
    (TauCeti.Probability.integrable_gammaPDFReal hk hr).aestronglyMeasurable.restrict.mul hg_meas
  refine ((TauCeti.Probability.integrable_gammaPDFReal hk hr).integrableOn.mul_const C).mono'
    haes ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_of_nonneg (mul_nonneg (gammaPDFReal_nonneg hk hr x) (hg_bound x hx).1)]
  exact mul_le_mul_of_nonneg_left (hg_bound x hx).2 (gammaPDFReal_nonneg hk hr x)

private lemma integral_gammaPDFReal_mul_pos {k r b : ℝ} (hk : 0 < k) (hr : 0 < r) (hb : 0 < b)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Icc 0 b))
    (hg_nonneg : ∀ y ∈ Icc 0 b, 0 ≤ g y)
    (hg_le : ∀ y ∈ Ioc 0 b, g y ≤ 1)
    (hg_mid : 0 < g (b / 2)) :
    0 < ∫ y in (0 : ℝ)..b, gammaPDFReal k r y * g y := by
  have hb4 : 0 < b / 4 := by linarith
  have hb4_le : b / 4 ≤ b := by linarith
  have hint1 : IntervalIntegrable (fun y ↦ gammaPDFReal k r y * g y) volume 0 (b / 4) :=
    intervalIntegrable_gammaPDFReal_mul hk hr hb4.le
      (((hg_cont.mono (Icc_subset_Icc_right hb4_le)).aestronglyMeasurable
        measurableSet_Icc).mono_set Ioc_subset_Icc_self)
      fun y hy ↦ ⟨hg_nonneg y ⟨hy.1.le, hy.2.trans hb4_le⟩, hg_le y ⟨hy.1, hy.2.trans hb4_le⟩⟩
  have hcont2 : ContinuousOn (fun y ↦ gammaPDFReal k r y * g y) (Icc (b / 4) b) := by
    have heq : EqOn (gammaPDFReal k r)
        (fun y ↦ r ^ k / Real.Gamma k * y ^ (k - 1) * Real.exp (-(r * y))) (Icc (b / 4) b) :=
      fun y hy ↦ TauCeti.Probability.gammaPDFReal_of_nonneg (hb4.trans_le hy.1).le
    refine (ContinuousOn.congr ?_ heq).mul (hg_cont.mono (Icc_subset_Icc_left hb4.le))
    intro y hy
    have hyne : y ≠ 0 := (hb4.trans_le hy.1).ne'
    have hcat : ContinuousAt
        (fun s : ℝ ↦ r ^ k / Real.Gamma k * s ^ (k - 1) * Real.exp (-(r * s))) y :=
      (continuousAt_const.mul (continuousAt_rpow_const y _ (Or.inl hyne))).mul
        ((continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousAt)
    exact hcat.continuousWithinAt
  have hpos1 : 0 ≤ ∫ y in (0 : ℝ)..(b / 4), gammaPDFReal k r y * g y :=
    intervalIntegral.integral_nonneg hb4.le fun y hy ↦
      mul_nonneg (gammaPDFReal_nonneg hk hr y) (hg_nonneg y ⟨hy.1, hy.2.trans hb4_le⟩)
  have hpos2 : 0 < ∫ y in (b / 4)..b, gammaPDFReal k r y * g y := by
    refine intervalIntegral.integral_pos (by linarith : b / 4 < b) hcont2 ?_ ?_
    · intro y hy
      exact mul_nonneg (gammaPDFReal_nonneg hk hr y) (hg_nonneg y ⟨hb4.le.trans hy.1.le, hy.2⟩)
    · refine ⟨b / 2, ⟨by linarith, by linarith⟩, ?_⟩
      exact mul_pos (gammaPDFReal_pos hk hr (half_pos hb)) hg_mid
  have hint2 : IntervalIntegrable (fun y ↦ gammaPDFReal k r y * g y) volume (b / 4) b :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le (by linarith)]; exact hcont2)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  linarith

/-- When `τ₁ < β₁`, `χ₁` is strictly positive (refuting line 194 of `arXiv:2410.21020v1`). -/
theorem chi1Integral_pos_of_tau1_lt_beta1 {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ}
    (hΩ2 : 0 < Ω2) (hΩ1 : 0 < Ω1) (hΩ0 : 0 < Ω0) (ha2 : 0 < a2)
    (hη : 0 < η) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hϖ : 0 ≤ ϖ) (hSI : 0 ≤ σSI2)
    (hσ2 : 0 < σ2) (hPS : 0 < P_S) (hγ1 : 0 < γth1)
    (hloop : η * ρ * ϖ * σSI2 < 1) (ha : (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1 < a1)
    (htb : tau1 a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 < beta1 η ρ ϖ σSI2 P_S P_th) :
    0 < chi1Integral m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 := by
  have hk2 : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m)
  have hk1 : (0 : ℝ) < ((2 * m * N : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 0 < 2 * m * N)
  have hk0 : (0 : ℝ) < ((m * N : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 0 < m * N)
  have hr2 : 0 < m / Ω2 := div_pos (by exact_mod_cast (by omega : 0 < m)) hΩ2
  have hr1 : 0 < m / Ω1 := div_pos (by exact_mod_cast (by omega : 0 < m)) hΩ1
  have hr0 : 0 < m / Ω0 := div_pos (by exact_mod_cast (by omega : 0 < m)) hΩ0
  have hphi1 : 0 ≤ phi1 η ρ ϖ σSI2 := phi1_nonneg hη.le hρ.le hϖ hSI hloop
  have ha' : a2 * γth1 < a1 := by nlinarith
  have hphi2 : 0 < phi2 η ρ ϖ σSI2 σ2 := phi2_pos hη hρ hσ2 hloop
  have ht1 : 0 < tau1 a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 :=
    tau1_pos hρ1 hσ2 hPS hγ1 ha
  have ht3_eq : tau3Star a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 =
      tau1 a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 := by
    rw [tau3Star_def, max_eq_right ht1.le]
  let t1 : ℝ := tau1 a1 a2 ρ η ϖ σSI2 σ2 P_S γth1
  let b1 : ℝ := beta1 η ρ ϖ σSI2 P_S P_th
  let th1 : ℝ := theta1 a1 a2 σ2 P_S γth1
  have hth1 : 0 < th1 := theta1_pos hσ2 hPS hγ1 ha'
  rw [chi1Integral_def]
  dsimp only
  rw [ht3_eq, ite_eq_left_iff.mpr (fun h ↦ absurd htb h)]
  let g_x : ℝ → ℝ → ℝ := fun x y ↦
    gammaCDF ((m * N : ℕ) : ℝ) (m / Ω0)
      ((γth1 - sinr11 a1 a2 σ2 P_S y) / (phi2 η ρ ϖ σSI2 σ2 * P_S * x))
  let inner : ℝ → ℝ := fun x ↦
    ∫ y in (0 : ℝ)..th1, gammaPDFReal ((2 * m * N : ℕ) : ℝ) (m / Ω1) y * g_x x y
  have hg_cont : ∀ x : ℝ, ContinuousOn (g_x x) (Icc 0 th1) := fun x ↦
    (continuous_gammaCDF _ _).comp_continuousOn
      (((continuousOn_const.sub
        ((continuousOn_sinr11 (a1 := a1) ha2.le hσ2 hPS).mono Icc_subset_Ici_self)).div_const _))
  have hint_inner : ∀ x : ℝ,
      IntervalIntegrable (fun y ↦ gammaPDFReal ((2 * m * N : ℕ) : ℝ) (m / Ω1) y * g_x x y)
        volume 0 th1 := fun x ↦
    intervalIntegrable_gammaPDFReal_mul hk1 hr1 hth1.le
      (((hg_cont x).aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self)
      fun _ _ ↦ ⟨gammaCDF_nonneg _ _ _, (gammaCDF_lt_one _ _ _).le⟩
  have hinner_pos : ∀ {x : ℝ}, 0 < x → 0 < inner x := by
    intro x hxpos
    refine integral_gammaPDFReal_mul_pos hk1 hr1 hth1 (hg_cont x)
      (fun _ _ ↦ gammaCDF_nonneg _ _ _)
      (fun _ _ ↦ (gammaCDF_lt_one _ _ _).le) ?_
    have hy0 : 0 < th1 / 2 := half_pos hth1
    have hsinr : sinr11 a1 a2 σ2 P_S (th1 / 2) < γth1 :=
      sinr11_lt_gamma1_of_lt_theta1 ha2.le hσ2 hPS ha' hy0.le (half_lt_self hth1)
    have harg : 0 < (γth1 - sinr11 a1 a2 σ2 P_S (th1 / 2)) /
        (phi2 η ρ ϖ σSI2 σ2 * P_S * x) :=
      div_pos (sub_pos.mpr hsinr) (by positivity)
    dsimp [g_x]
    rw [gammaCDF_def]
    exact TauCeti.regularizedGamma_pos hk0 (mul_pos hr0 harg)
  have hb1_pos : 0 < b1 := ht1.trans htb
  have hinner_b1 : 0 < inner b1 := hinner_pos hb1_pos
  have hinner_anti : AntitoneOn inner (Icc t1 b1) := by
    intro x hx y hy hxy
    have hxpos : 0 < x := ht1.trans_le hx.1
    refine intervalIntegral.integral_mono_on hth1.le (hint_inner y) (hint_inner x) fun s hs ↦ ?_
    refine mul_le_mul_of_nonneg_left (gammaCDF_monotone _ hr0.le ?_)
      (gammaPDFReal_nonneg hk1 hr1 s)
    have hnum_nn : 0 ≤ γth1 - sinr11 a1 a2 σ2 P_S s :=
      sub_nonneg.mpr (sinr11_le_gamma1_of_le_theta1 ha2.le hσ2 hPS ha' hs.1 hs.2)
    exact div_le_div_of_nonneg_left hnum_nn (by positivity)
      (mul_le_mul_of_nonneg_left hxy (by positivity))
  have hinner_meas : StronglyMeasurable inner := by
    have hinner_eq : inner = fun x ↦
        ∫ y in Ioc (0 : ℝ) th1, gammaPDFReal ((2 * m * N : ℕ) : ℝ) (m / Ω1) y * g_x x y := by
      ext x
      dsimp [inner]
      exact intervalIntegral.integral_of_le hth1.le
    have hK_meas : Measurable (fun p : ℝ × ℝ ↦
        gammaPDFReal ((2 * m * N : ℕ) : ℝ) (m / Ω1) p.2 * g_x p.1 p.2) := by
      dsimp [g_x]
      simp only [sinr11_def]
      fun_prop
    rw [hinner_eq]
    exact hK_meas.stronglyMeasurable.integral_prod_right'
  have hlow_int : ∫ x in t1..b1, gammaPDFReal ((2 * m : ℕ) : ℝ) (m / Ω2) x * inner b1 ≤
      ∫ x in t1..b1, gammaPDFReal ((2 * m : ℕ) : ℝ) (m / Ω2) x * inner x := by
    refine intervalIntegral.integral_mono_on htb.le
      ((TauCeti.Probability.integrable_gammaPDFReal hk2 hr2).intervalIntegrable.mul_const _)
      (intervalIntegrable_gammaPDFReal_mul (C := 1) hk2 hr2 htb.le
        hinner_meas.aestronglyMeasurable
        fun x hx ↦ ⟨(hinner_pos (ht1.trans hx.1)).le, ?_⟩)
      fun x hx ↦ mul_le_mul_of_nonneg_left
        (hinner_anti ⟨hx.1, hx.2⟩ ⟨htb.le, le_rfl⟩ hx.2) (gammaPDFReal_nonneg hk2 hr2 x)
    have h1 : inner x ≤
        ∫ y in (0 : ℝ)..th1, gammaPDFReal ((2 * m * N : ℕ) : ℝ) (m / Ω1) y *
          gammaCDF ((m * N : ℕ) : ℝ) (m / Ω0) (γth1 / (phi2 η ρ ϖ σSI2 σ2 * P_S * t1)) := by
      refine intervalIntegral.integral_mono_on hth1.le (hint_inner x)
        ((TauCeti.Probability.integrable_gammaPDFReal hk1 hr1).intervalIntegrable.mul_const _)
        fun y hy ↦ ?_
      refine mul_le_mul_of_nonneg_left (gammaCDF_monotone _ hr0.le ?_)
        (gammaPDFReal_nonneg hk1 hr1 y)
      have ha1 : 0 < a1 := by nlinarith
      have hs_nn : 0 ≤ sinr11 a1 a2 σ2 P_S y := by
        have hy0 := hy.1
        rw [sinr11_def]
        exact div_nonneg (by positivity) (by positivity)
      have hden_pos : 0 < phi2 η ρ ϖ σSI2 σ2 * P_S * t1 := mul_pos (mul_pos hphi2 hPS) ht1
      exact div_le_div₀ hγ1.le (by linarith) hden_pos
        (mul_le_mul_of_nonneg_left hx.1.le (by positivity))
    rw [intervalIntegral.integral_mul_const, integral_gammaPDFReal hk1 hr1 hth1.le,
      gammaCDF_of_nonpos hr1.le le_rfl, sub_zero] at h1
    exact h1.trans ((mul_le_of_le_one_left (gammaCDF_nonneg _ _ _) (gammaCDF_lt_one _ _ _).le).trans
      (gammaCDF_lt_one _ _ _).le)
  rw [intervalIntegral.integral_mul_const, integral_gammaPDFReal hk2 hr2 htb.le] at hlow_int
  have hcdf_diff : 0 < gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2) b1 -
      gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2) t1 := by
    rw [gammaCDF_def, gammaCDF_def]
    exact sub_pos.mpr (TauCeti.strictMonoOn_regularizedGamma hk2
      (mul_pos hr2 ht1).le (mul_pos hr2 hb1_pos).le (mul_lt_mul_of_pos_left htb hr2))
  exact (mul_pos hcdf_diff hinner_b1).trans_le hlow_int

theorem chi1Integral_nonneg {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ}
    (hΩ2 : 0 < Ω2) (hΩ1 : 0 < Ω1) (hΩ0 : 0 < Ω0) (ha2 : 0 < a2)
    (hη : 0 < η) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hϖ : 0 ≤ ϖ) (hSI : 0 ≤ σSI2)
    (hσ2 : 0 < σ2) (hPS : 0 < P_S) (hγ1 : 0 < γth1)
    (hloop : η * ρ * ϖ * σSI2 < 1) (ha : (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1 < a1) :
    0 ≤ chi1Integral m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 := by
  rcases le_or_gt (beta1 η ρ ϖ σSI2 P_S P_th) (tau1 a1 a2 ρ η ϖ σSI2 σ2 P_S γth1) with hle | hlt
  · rw [chi1Integral_eq_zero_of_beta1_le_tau1 hle]
  · exact (chi1Integral_pos_of_tau1_lt_beta1 hm hN hΩ2 hΩ1 hΩ0 ha2 hη hρ hρ1 hϖ hSI hσ2 hPS hγ1
      hloop ha hlt).le

theorem chi2X21Integral_pos {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {Ω1 Ω0 a1 a2 η σ2 P_S P_th γth1 : ℝ}
    (hΩ1 : 0 < Ω1) (hΩ0 : 0 < Ω0) (ha2 : 0 < a2) (hη : 0 < η)
    (hσ2 : 0 < σ2) (hPS : 0 < P_S) (hPth : 0 < P_th) (hγ1 : 0 < γth1)
    (ha : a2 * γth1 < a1) :
    0 < chi2X21Integral m N Ω1 Ω0 a1 a2 η σ2 P_S P_th γth1 := by
  have hk1 : (0 : ℝ) < ((2 * m * N : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 0 < 2 * m * N)
  have hk0 : (0 : ℝ) < ((m * N : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 0 < m * N)
  have hr1 : 0 < m / Ω1 := div_pos (by exact_mod_cast (by omega : 0 < m)) hΩ1
  have hr0 : 0 < m / Ω0 := div_pos (by exact_mod_cast (by omega : 0 < m)) hΩ0
  let th1 : ℝ := theta1 a1 a2 σ2 P_S γth1
  have hth1 : 0 < th1 := theta1_pos hσ2 hPS hγ1 ha
  rw [chi2X21Integral_def]
  dsimp only
  let g_0 : ℝ → ℝ := fun y ↦
    gammaCDF ((m * N : ℕ) : ℝ) (m / Ω0) (σ2 / (η * P_th) * (γth1 - sinr11 a1 a2 σ2 P_S y))
  have hg_cont : ContinuousOn g_0 (Icc 0 th1) :=
    (continuous_gammaCDF _ _).comp_continuousOn
      (continuousOn_const.mul
        (continuousOn_const.sub
          ((continuousOn_sinr11 (a1 := a1) ha2.le hσ2 hPS).mono Icc_subset_Ici_self)))
  refine integral_gammaPDFReal_mul_pos hk1 hr1 hth1 hg_cont
    (fun _ _ ↦ gammaCDF_nonneg _ _ _) (fun _ _ ↦ (gammaCDF_lt_one _ _ _).le) ?_
  have hy0 : 0 < th1 / 2 := half_pos hth1
  have hsinr : sinr11 a1 a2 σ2 P_S (th1 / 2) < γth1 :=
    sinr11_lt_gamma1_of_lt_theta1 ha2.le hσ2 hPS ha hy0.le (half_lt_self hth1)
  have harg : 0 < σ2 / (η * P_th) * (γth1 - sinr11 a1 a2 σ2 P_S (th1 / 2)) :=
    mul_pos (div_pos hσ2 (mul_pos hη hPth)) (sub_pos.mpr hsinr)
  rw [gammaCDF_def]
  exact TauCeti.regularizedGamma_pos hk0 (mul_pos hr0 harg)

theorem outageProbU1DLExact_pos {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ}
    (hΩ2 : 0 < Ω2) (hΩ1 : 0 < Ω1) (hΩ0 : 0 < Ω0) (ha2 : 0 < a2)
    (hη : 0 < η) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hϖ : 0 ≤ ϖ) (hSI : 0 ≤ σSI2)
    (hσ2 : 0 < σ2) (hPS : 0 < P_S) (hPth : 0 < P_th) (hγ1 : 0 < γth1)
    (hloop : η * ρ * ϖ * σSI2 < 1) (ha : (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1 < a1) :
    0 < outageProbU1DLExact m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 := by
  have hphi1 : 0 ≤ phi1 η ρ ϖ σSI2 := phi1_nonneg hη.le hρ.le hϖ hSI hloop
  have ha' : a2 * γth1 < a1 := by nlinarith
  have h1 : 0 ≤ chi1Integral m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 :=
    chi1Integral_nonneg hm hN hΩ2 hΩ1 hΩ0 ha2 hη hρ hρ1 hϖ hSI hσ2 hPS hγ1 hloop ha
  have h2 : 0 < chi2 m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 := by
    rw [chi2_def]
    exact mul_pos (sub_pos.mpr (gammaCDF_lt_one _ _ _))
      (chi2X21Integral_pos hm hN hΩ1 hΩ0 ha2 hη hσ2 hPS hPth hγ1 ha')
  have h3 : 0 ≤ chi3 m N Ω2 Ω1 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 := by
    rw [chi3_def]
    exact mul_nonneg (gammaCDF_nonneg _ _ _) (gammaCDF_nonneg _ _ _)
  have h4 : 0 ≤ chi4 m N Ω2 Ω1 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 := by
    rw [chi4_def]
    exact mul_nonneg (le_max_left 0 _) (gammaCDF_nonneg _ _ _)
  rw [outageProbU1DLExact_def]
  linarith

/-! ### Exact outage probability theorem `outageProbU1DL_eq_exact` -/

private lemma indepFun_fst_snd_of_indepFun_prod {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hXY : IndepFun X Y P) (hXYZ : IndepFun (fun ω ↦ (X ω, Y ω)) Z P) :
    IndepFun X (fun ω ↦ (Y ω, Z ω)) P := by
  let μX : Measure α := P.map X
  let μY : Measure β := P.map Y
  let μZ : Measure γ := P.map Z
  have hlawX : HasLaw X μX P := ⟨hX.aemeasurable, rfl⟩
  have hlawY : HasLaw Y μY P := ⟨hY.aemeasurable, rfl⟩
  have hlawZ : HasLaw Z μZ P := ⟨hZ.aemeasurable, rfl⟩
  have _ : IsProbabilityMeasure μX :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hX.aemeasurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have _ : IsProbabilityMeasure μY :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hY.aemeasurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have _ : IsProbabilityMeasure μZ :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hZ.aemeasurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hlawXY : HasLaw (fun ω ↦ (X ω, Y ω)) (μX.prod μY) P :=
    (indepFun_iff_hasLaw_prodMk_prod hlawX hlawY).mp hXY
  have hlawXYZ : HasLaw (fun ω ↦ ((X ω, Y ω), Z ω)) ((μX.prod μY).prod μZ) P :=
    (indepFun_iff_hasLaw_prodMk_prod hlawXY hlawZ).mp hXYZ
  have hlaw_assoc : HasLaw (fun ω ↦ (X ω, (Y ω, Z ω))) (μX.prod (μY.prod μZ)) P := by
    refine ⟨(hX.prodMk (hY.prodMk hZ)).aemeasurable, ?_⟩
    have hcomp : (fun ω ↦ (X ω, (Y ω, Z ω))) =
        (MeasurableEquiv.prodAssoc : (α × β) × γ ≃ᵐ α × (β × γ)) ∘
          (fun ω ↦ ((X ω, Y ω), Z ω)) := rfl
    rw [hcomp, ← Measure.map_map (MeasurableEquiv.prodAssoc).measurable
      ((hX.prodMk hY).prodMk hZ), hlawXYZ.map_eq]
    exact Measure.prodAssoc_prod
  have hlawYZ : HasLaw (fun ω ↦ (Y ω, Z ω)) (μY.prod μZ) P := by
    refine ⟨(hY.prodMk hZ).aemeasurable, ?_⟩
    have hcomp : (fun ω ↦ (Y ω, Z ω)) = Prod.snd ∘ (fun ω ↦ (X ω, (Y ω, Z ω))) := rfl
    rw [hcomp, ← Measure.map_map measurable_snd (hX.prodMk (hY.prodMk hZ)),
      hlaw_assoc.map_eq, Measure.map_snd_prod, measure_univ, one_smul]
  exact (indepFun_iff_hasLaw_prodMk_prod hlawX hlawYZ).mpr hlaw_assoc

private lemma indepFun_fst_of_indepFun_prod {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hXY : IndepFun X Y P) (hXYZ : IndepFun (fun ω ↦ (X ω, Y ω)) Z P) :
    IndepFun X Z P :=
  (indepFun_fst_snd_of_indepFun_prod hX hY hZ hXY hXYZ).comp measurable_id measurable_snd

private lemma ae_pos_of_hasLaw_gammaMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {k r : ℝ} (hX : HasLaw X (gammaMeasure k r) P) :
    ∀ᵐ ω ∂P, 0 < X ω := by
  rw [ae_iff]
  have h0 := ae_iff.mp (TauCeti.Probability.ae_pos_gammaMeasure k r)
  have hpre : {ω | ¬ 0 < X ω} = X ⁻¹' (Ioi (0 : ℝ))ᶜ := rfl
  rw [hpre, ← Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Ioi.compl,
    hX.map_eq]
  exact h0

private lemma measureReal_eq_singleton_of_hasLaw_gammaMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {k r : ℝ} (hX : HasLaw X (gammaMeasure k r) P) (c : ℝ) :
    P.real {ω | X ω = c} = 0 := by
  have _ : NullSingletonClass (gammaMeasure k r) := inferInstance
  have hm : MeasurableSet ({c} : Set ℝ) := measurableSet_singleton c
  have hpre : {ω | X ω = c} = X ⁻¹' {c} := rfl
  rw [measureReal_def, hpre, ← Measure.map_apply_of_aemeasurable hX.aemeasurable hm, hX.map_eq,
    measure_singleton, ENNReal.toReal_zero]

/-- Exact outage probability identity `P_1 = χ₁ + χ₂ + χ₃ + χ₄` for `U_1` with direct link
(Section III.B.1, Eqs. (6)–(8)). -/
theorem outageProbU1DL_eq_exact {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ}
    (hΩ2 : 0 < Ω2) (hΩ1 : 0 < Ω1) (hΩ0 : 0 < Ω0)
    (ha2 : 0 < a2) (hη : 0 < η) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hϖ : 0 ≤ ϖ) (hSI : 0 ≤ σSI2) (hσ2 : 0 < σ2) (hPS : 0 < P_S) (hPth : 0 < P_th)
    (hloop : η * ρ * ϖ * σSI2 < 1) (hγ1 : 0 < γth1)
    (ha : (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1 < a1)
    {h2 : Ω → Matrix (Fin 2) (Fin 1) ℂ}
    {h1 : Ω → Matrix (Fin 2) (Fin N) ℂ}
    {h0 : Ω → Matrix (Fin 1) (Fin N) ℂ}
    (hh2 : IsNakagamiChannel P m Ω2 h2)
    (hh1 : IsNakagamiChannel P m Ω1 h1)
    (hh0 : IsNakagamiChannel P m Ω0 h0)
    (hind21 : IndepFun h2 h1 P)
    (hind210 : IndepFun (fun ω ↦ (h2 ω, h1 ω)) h0 P) :
    P.real {ω |
      (γth1 < sinr21 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th (frobeniusNormSq (h2 ω)) ∧
        sinr1 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th
          (frobeniusNormSq (h2 ω)) (frobeniusNormSq (h1 ω)) (frobeniusNormSq (h0 ω)) < γth1) ∨
      (sinr21 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th (frobeniusNormSq (h2 ω)) < γth1 ∧
        sinr11 a1 a2 σ2 P_S (frobeniusNormSq (h1 ω)) < γth1)} =
      outageProbU1DLExact m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 := by
  let X2 : Ω → ℝ := fun ω ↦ frobeniusNormSq (h2 ω)
  let X1 : Ω → ℝ := fun ω ↦ frobeniusNormSq (h1 ω)
  let X0 : Ω → ℝ := fun ω ↦ frobeniusNormSq (h0 ω)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hk2 : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m)
  have hk1 : (0 : ℝ) < ((2 * m * N : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 0 < 2 * m * N)
  have hk0 : (0 : ℝ) < ((m * N : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 0 < m * N)
  have hr2 : 0 < m / Ω2 := div_pos hm_pos hΩ2
  have hr1 : 0 < m / Ω1 := div_pos hm_pos hΩ1
  have hr0 : 0 < m / Ω0 := div_pos hm_pos hΩ0
  have _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (by omega)
  have hX2 : HasLaw X2 (gammaMeasure ((2 * m : ℕ) : ℝ) (m / Ω2)) P := by
    simpa [X2, Nat.cast_mul] using
      hasLaw_frobeniusNormSq_of_isNakagamiChannel hm_pos hΩ2 hh2
  have hX1 : HasLaw X1 (gammaMeasure ((2 * m * N : ℕ) : ℝ) (m / Ω1)) P := by
    have hraw := hasLaw_frobeniusNormSq_of_isNakagamiChannel hm_pos hΩ1 hh1
    have hshape : (((Fintype.card (Fin 2) * Fintype.card (Fin N) : ℕ) : ℝ) * (m : ℝ)) =
        ((2 * m * N : ℕ) : ℝ) := by
      simp only [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
      ring
    rwa [hshape] at hraw
  have hX0 : HasLaw X0 (gammaMeasure ((m * N : ℕ) : ℝ) (m / Ω0)) P := by
    have hraw := hasLaw_frobeniusNormSq_of_isNakagamiChannel hm_pos hΩ0 hh0
    have hshape : (((Fintype.card (Fin 1) * Fintype.card (Fin N) : ℕ) : ℝ) * (m : ℝ)) =
        ((m * N : ℕ) : ℝ) := by
      simp only [Fintype.card_fin, one_mul, Nat.cast_mul]
      ring
    rwa [hshape] at hraw
  have hmeas2 : Measurable h2 :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      ((isNakagamiChannel_def _ _ _ _).mp hh2).1 i j
  have hmeas1 : Measurable h1 :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      ((isNakagamiChannel_def _ _ _ _).mp hh1).1 i j
  have hmeas0 : Measurable h0 :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      ((isNakagamiChannel_def _ _ _ _).mp hh0).1 i j
  have hX2m : Measurable X2 := measurable_frobeniusNormSq.comp hmeas2
  have hX1m : Measurable X1 := measurable_frobeniusNormSq.comp hmeas1
  have hX0m : Measurable X0 := measurable_frobeniusNormSq.comp hmeas0
  have hX21 : IndepFun X2 X1 P :=
    hind21.comp measurable_frobeniusNormSq measurable_frobeniusNormSq
  have hX21_0 : IndepFun (fun ω ↦ (X2 ω, X1 ω)) X0 P :=
    hind210.comp (measurable_frobeniusNormSq.prodMap measurable_frobeniusNormSq)
      measurable_frobeniusNormSq
  have hX2_10 : IndepFun X2 (fun ω ↦ (X1 ω, X0 ω)) P :=
    indepFun_fst_snd_of_indepFun_prod hX2m hX1m hX0m hX21 hX21_0
  have hphi1 : 0 ≤ phi1 η ρ ϖ σSI2 := phi1_nonneg hη.le hρ.le hϖ hSI hloop
  have ha' : a2 * γth1 < a1 := by nlinarith
  have hb1 : 0 < beta1 η ρ ϖ σSI2 P_S P_th := beta1_pos hρ hPS hPth hloop
  have ht1 : 0 < tau1 a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 := tau1_pos hρ1 hσ2 hPS hγ1 ha
  have hth1 : 0 < theta1 a1 a2 σ2 P_S γth1 := theta1_pos hσ2 hPS hγ1 ha'
  let b1 := beta1 η ρ ϖ σSI2 P_S P_th
  let E_A : Set Ω := {ω | γth1 < sinr21 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th (X2 ω) ∧
    sinr1 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th (X2 ω) (X1 ω) (X0 ω) < γth1}
  let E_B : Set Ω := {ω | sinr21 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th (X2 ω) < γth1 ∧
    sinr11 a1 a2 σ2 P_S (X1 ω) < γth1}
  have hEA_meas : MeasurableSet E_A :=
    (measurableSet_lt measurable_const ((measurable_sinr21 _ _ _ _ _ _ _ _ _).comp hX2m)).inter
      (measurableSet_lt ((measurable_sinr1 _ _ _ _ _ _ _ _ _).comp
        ((hX2m.prodMk hX1m).prodMk hX0m)) measurable_const)
  have hEB_meas : MeasurableSet E_B :=
    (measurableSet_lt ((measurable_sinr21 _ _ _ _ _ _ _ _ _).comp hX2m) measurable_const).inter
      (measurableSet_lt ((measurable_sinr11 _ _ _ _).comp hX1m) measurable_const)
  have hdisj_AB : Disjoint E_A E_B := by
    rw [Set.disjoint_left]
    intro ω hA hB
    linarith [hA.1, hB.1]
  have hsplit_AB : P.real (E_A ∪ E_B) = P.real E_A + P.real E_B :=
    measureReal_union hdisj_AB hEB_meas (measure_ne_top P _) (measure_ne_top P _)
  let H_le : Set Ω := {ω | X2 ω ≤ b1}
  let H_gt : Set Ω := {ω | b1 < X2 ω}
  have hHle_meas : MeasurableSet H_le := measurableSet_Iic.preimage hX2m
  have hHgt_meas : MeasurableSet H_gt := measurableSet_Ioi.preimage hX2m
  have hH_disj : Disjoint H_le H_gt := by
    rw [Set.disjoint_left]
    intro ω h1' h2'
    dsimp [H_le, H_gt] at h1' h2'
    exact not_lt.mpr h1' h2'
  have hH_union : H_le ∪ H_gt = Set.univ := by
    ext ω; simp [H_le, H_gt, le_or_gt]
  have hEA_split : P.real E_A = P.real (E_A ∩ H_le) + P.real (E_A ∩ H_gt) := by
    have hu : (E_A ∩ H_le) ∪ (E_A ∩ H_gt) = E_A := by
      rw [← Set.inter_union_distrib_left, hH_union, Set.inter_univ]
    conv_lhs => rw [← hu]
    exact measureReal_union (hH_disj.mono inf_le_right inf_le_right) (hEA_meas.inter hHgt_meas)
      (measure_ne_top P _) (measure_ne_top P _)
  have hEB_split : P.real E_B = P.real (E_B ∩ H_le) + P.real (E_B ∩ H_gt) := by
    have hu : (E_B ∩ H_le) ∪ (E_B ∩ H_gt) = E_B := by
      rw [← Set.inter_union_distrib_left, hH_union, Set.inter_univ]
    conv_lhs => rw [← hu]
    exact measureReal_union (hH_disj.mono inf_le_right inf_le_right) (hEB_meas.inter hHgt_meas)
      (measure_ne_top P _) (measure_ne_top P _)
  -- Term 1: P.real (E_A ∩ H_le) = chi1Integral
  have hterm1 : P.real (E_A ∩ H_le) =
      chi1Integral m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 := by
    let t3 := tau3Star a1 a2 ρ η ϖ σSI2 σ2 P_S γth1
    have ht3_eq : t3 = tau1 a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 := by
      dsimp [t3]; rw [tau3Star_def, max_eq_right ht1.le]
    rcases le_or_gt b1 t3 with hle | hlt
    · rw [chi1Integral_def]
      dsimp only
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hle))]
      have hempty : E_A ∩ H_le = ∅ := by
        ext ω
        simp only [E_A, H_le, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro hgt hxle
        have hx0 : 0 ≤ X2 ω := frobeniusNormSq_nonneg (h2 ω)
        have hxt1 := (sinr21_gt_iff_of_le_beta1 ha2.le hη.le hρ hρ1 hϖ hSI hσ2 hPS hloop ha hx0
          hxle).mp hgt.1
        dsimp [b1] at hle hxle
        linarith [ht3_eq]
      rw [hempty, measureReal_empty]
    · rw [chi1Integral_def]
      dsimp only
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
      let g : ℝ → ℝ → ℝ := fun x y ↦
        (γth1 - sinr11 a1 a2 σ2 P_S y) / (phi2 η ρ ϖ σSI2 σ2 * P_S * x)
      have hgm : Measurable (Function.uncurry g) := by
        dsimp [g]
        simp only [sinr11_def]
        fun_prop
      have hne_b1 : ∀ᵐ ω ∂P, X2 ω ≠ b1 := by
        simp only [ae_iff, ne_eq, Classical.not_not]
        have h0 := measureReal_eq_singleton_of_hasLaw_gammaMeasure hX2 b1
        rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h0
        exact h0.resolve_right (measure_ne_top P _)
      have hae_eq : (E_A ∩ H_le) =ᵐ[P]
          {ω | t3 < X2 ω ∧ X2 ω < b1 ∧ 0 < X1 ω ∧ X1 ω < theta1 a1 a2 σ2 P_S γth1 ∧
            X0 ω < g (X2 ω) (X1 ω)} := by
        filter_upwards [ae_pos_of_hasLaw_gammaMeasure hX2, ae_pos_of_hasLaw_gammaMeasure hX1,
          hne_b1] with ω h2pos h1pos hneb1
        simp only [E_A, H_le, Set.mem_inter_iff, Set.mem_ofPred_eq]
        have hx0 : 0 ≤ X0 ω := frobeniusNormSq_nonneg (h0 ω)
        constructor
        · rintro ⟨⟨h21, h1⟩, hle'⟩
          have ht1_lt : tau1 a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 < X2 ω :=
            (sinr21_gt_iff_of_le_beta1 ha2.le hη.le hρ hρ1 hϖ hSI hσ2 hPS hloop ha h2pos.le
              hle').mp h21
          have ht3_lt : t3 < X2 ω := ht3_eq ▸ ht1_lt
          have hb1_lt : X2 ω < b1 := lt_of_le_of_ne hle' hneb1
          have h1_iff := (sinr1_lt_iff_of_pos_le_beta1 ha2.le hη hρ hσ2 hPS hPth.le hloop ha'
            h2pos hle' h1pos.le hx0).mp h1
          exact ⟨ht3_lt, hb1_lt, h1pos, h1_iff.1, h1_iff.2⟩
        · rintro ⟨ht3_lt, hb1_lt, _, hx1lt, hx0lt⟩
          have ht1_lt : tau1 a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 < X2 ω := ht3_eq ▸ ht3_lt
          have h21 := (sinr21_gt_iff_of_le_beta1 ha2.le hη.le hρ hρ1 hϖ hSI hσ2 hPS hloop ha
            h2pos.le hb1_lt.le).mpr ht1_lt
          have h1 := (sinr1_lt_iff_of_pos_le_beta1 ha2.le hη hρ hσ2 hPS hPth.le hloop ha'
            h2pos hb1_lt.le h1pos.le hx0).mpr ⟨hx1lt, hx0lt⟩
          exact ⟨⟨h21, h1⟩, hb1_lt.le⟩
      have hmeas_ae : P.real (E_A ∩ H_le) =
          P.real {ω | t3 < X2 ω ∧ X2 ω < b1 ∧ 0 < X1 ω ∧ X1 ω < theta1 a1 a2 σ2 P_S γth1 ∧
            X0 ω < g (X2 ω) (X1 ω)} := by
        rw [measureReal_def, measureReal_def, measure_congr hae_eq]
      rw [hmeas_ae]
      have ht3_nn : 0 ≤ t3 := by dsimp [t3]; rw [tau3Star_def]; exact le_max_left 0 _
      exact gammaMeasure_prod3_lt_integral hk2 hr2 hk1 hr1 hk0 hr0 hX2 hX1 hX0 hX21 hX21_0
        ht3_nn hlt.le le_rfl hth1.le hgm
  -- Term 2: P.real (E_A ∩ H_gt) = chi2
  have hterm2 : P.real (E_A ∩ H_gt) =
      chi2 m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 := by
    let b3s := beta3Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1
    let g2 : ℝ → ℝ := fun y ↦ σ2 / (η * P_th) * (γth1 - sinr11 a1 a2 σ2 P_S y)
    have hg2m : Measurable g2 := by
      dsimp [g2]
      simp only [sinr11_def]
      fun_prop
    have hae_eq : (E_A ∩ H_gt) =ᵐ[P]
        {ω | b3s < X2 ω ∧ 0 < X1 ω ∧ X1 ω < theta1 a1 a2 σ2 P_S γth1 ∧ X0 ω < g2 (X1 ω)} := by
      filter_upwards [ae_pos_of_hasLaw_gammaMeasure hX1] with ω h1pos
      simp only [E_A, H_gt, Set.mem_inter_iff, Set.mem_ofPred_eq]
      have hx2 : 0 ≤ X2 ω := frobeniusNormSq_nonneg (h2 ω)
      have hx0 : 0 ≤ X0 ω := frobeniusNormSq_nonneg (h0 ω)
      constructor
      · rintro ⟨⟨h21, h1⟩, hxgt⟩
        have hb2_lt : beta2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 < X2 ω :=
          (sinr21_gt_iff_of_gt_beta1 ha2.le hη.le hρ1 hϖ hSI hσ2 hPS hPth.le ha' hx2 hxgt).mp h21
        have hb3s_lt : b3s < X2 ω := by
          dsimp [b3s]; rw [beta3Star_def]; exact max_lt hxgt hb2_lt
        have h1_iff := (sinr1_lt_iff_of_gt_beta1 ha2.le hη hσ2 hPS hPth ha' hxgt h1pos.le
          hx0).mp h1
        have hx0_lt : X0 ω < g2 (X1 ω) := by
          dsimp [g2]
          linarith [h1_iff.2, show (γth1 - sinr11 a1 a2 σ2 P_S (X1 ω)) * σ2 / (η * P_th) =
            σ2 / (η * P_th) * (γth1 - sinr11 a1 a2 σ2 P_S (X1 ω)) by ring]
        exact ⟨hb3s_lt, h1pos, h1_iff.1, hx0_lt⟩
      · rintro ⟨hb3s_lt, _, hx1lt, hx0_lt⟩
        have hb3s_unfold : max b1 (beta2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1) < X2 ω := by
          have h := hb3s_lt; dsimp [b3s] at h; rwa [beta3Star_def] at h
        have hxgt : b1 < X2 ω := (le_max_left _ _).trans_lt hb3s_unfold
        have hb2_lt : beta2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 < X2 ω :=
          (le_max_right _ _).trans_lt hb3s_unfold
        have h21 := (sinr21_gt_iff_of_gt_beta1 ha2.le hη.le hρ1 hϖ hSI hσ2 hPS hPth.le ha' hx2
          hxgt).mpr hb2_lt
        have hx0_lt' : X0 ω < (γth1 - sinr11 a1 a2 σ2 P_S (X1 ω)) * σ2 / (η * P_th) := by
          dsimp [g2] at hx0_lt
          linarith [hx0_lt, show (γth1 - sinr11 a1 a2 σ2 P_S (X1 ω)) * σ2 / (η * P_th) =
            σ2 / (η * P_th) * (γth1 - sinr11 a1 a2 σ2 P_S (X1 ω)) by ring]
        have h1 := (sinr1_lt_iff_of_gt_beta1 ha2.le hη hσ2 hPS hPth ha' hxgt h1pos.le
          hx0).mpr ⟨hx1lt, hx0_lt'⟩
        exact ⟨⟨h21, h1⟩, hxgt⟩
    have hmeas_ae : P.real (E_A ∩ H_gt) =
        P.real {ω | b3s < X2 ω ∧ 0 < X1 ω ∧
          X1 ω < theta1 a1 a2 σ2 P_S γth1 ∧ X0 ω < g2 (X1 ω)} := by
      rw [measureReal_def, measureReal_def, measure_congr hae_eq]
    let S2 : Set ℝ := Ioi b3s
    let S10 : Set (ℝ × ℝ) :=
      ({p | 0 < p.1} ∩ {p | p.1 < theta1 a1 a2 σ2 P_S γth1}) ∩ {p | p.2 < g2 p.1}
    have hS2m : MeasurableSet S2 := measurableSet_Ioi
    have hS10m : MeasurableSet S10 :=
      ((measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_const)).inter
        (measurableSet_lt measurable_snd (hg2m.comp measurable_fst))
    have hset_inter :
        {ω | b3s < X2 ω ∧ 0 < X1 ω ∧ X1 ω < theta1 a1 a2 σ2 P_S γth1 ∧ X0 ω < g2 (X1 ω)} =
          (X2 ⁻¹' S2) ∩ ((fun ω ↦ (X1 ω, X0 ω)) ⁻¹' S10) := by
      ext ω; simp [S2, S10, and_assoc]
    have hind_mul : P.real ((X2 ⁻¹' S2) ∩ ((fun ω ↦ (X1 ω, X0 ω)) ⁻¹' S10)) =
        P.real (X2 ⁻¹' S2) * P.real ((fun ω ↦ (X1 ω, X0 ω)) ⁻¹' S10) := by
      simp only [measureReal_def]
      rw [indepFun_iff_measure_inter_preimage_eq_mul.mp hX2_10 S2 S10 hS2m hS10m,
        ENNReal.toReal_mul]
    rw [hmeas_ae, hset_inter, hind_mul]
    have hp2 : P.real (X2 ⁻¹' S2) =
        1 - gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2) b3s :=
      measureReal_gt_of_hasLaw_gammaMeasure hk2 hr2 hX2 b3s
    have hp10 : P.real ((fun ω ↦ (X1 ω, X0 ω)) ⁻¹' S10) =
        chi2X21Integral m N Ω1 Ω0 a1 a2 η σ2 P_S P_th γth1 := by
      have heq10 : (fun ω ↦ (X1 ω, X0 ω)) ⁻¹' S10 =
          {ω | 0 < X1 ω ∧ X1 ω < theta1 a1 a2 σ2 P_S γth1 ∧ X0 ω < g2 (X1 ω)} := by
        ext ω; simp [S10, and_assoc]
      rw [heq10, chi2X21Integral_def]
      exact gammaMeasure_prod_lt_integral hk1 hr1 hk0 hr0 hX1 hX0
        (indepFun_fst_of_indepFun_prod hX1m hX2m hX0m hX21.symm
          (hX21_0.comp (MeasurableEquiv.prodComm).measurable measurable_id))
        le_rfl hth1.le hg2m
    rw [hp2, hp10, chi2_def]
  -- Term 3: P.real (E_B ∩ H_le) = chi3
  have hterm3 : P.real (E_B ∩ H_le) =
      chi3 m N Ω2 Ω1 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 := by
    let t2s := tau2Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1
    have hae_eq : (E_B ∩ H_le) =ᵐ[P]
        {ω | X2 ω < t2s ∧ X1 ω < theta1 a1 a2 σ2 P_S γth1} := by
      have hne_b1 : ∀ᵐ ω ∂P, X2 ω ≠ b1 := by
        simp only [ae_iff, ne_eq, Classical.not_not]
        have h0 := measureReal_eq_singleton_of_hasLaw_gammaMeasure hX2 b1
        rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h0
        exact h0.resolve_right (measure_ne_top P _)
      filter_upwards [hne_b1] with ω hneb1
      simp only [E_B, H_le, Set.mem_inter_iff, Set.mem_ofPred_eq]
      have hx2 : 0 ≤ X2 ω := frobeniusNormSq_nonneg (h2 ω)
      have hx1 : 0 ≤ X1 ω := frobeniusNormSq_nonneg (h1 ω)
      constructor
      · rintro ⟨⟨h21, h11⟩, hxle⟩
        have hxt1 := (sinr21_lt_iff_of_le_beta1 ha2.le hη.le hρ hρ1 hϖ hSI hσ2 hPS hloop ha hx2
          hxle).mp h21
        have hxb1 : X2 ω < b1 := lt_of_le_of_ne hxle hneb1
        have hxth1 := (sinr11_lt_iff ha2.le hσ2 hPS ha' hx1).mp h11
        have hxt2s : X2 ω < t2s := by
          dsimp [t2s]; rw [tau2Star_def]; exact lt_min hxt1 hxb1
        exact ⟨hxt2s, hxth1⟩
      · rintro ⟨hxt2s, hxth1⟩
        have hxt2s_unfold : X2 ω < min (tau1 a1 a2 ρ η ϖ σSI2 σ2 P_S γth1) b1 := by
          have h := hxt2s; dsimp [t2s] at h; rwa [tau2Star_def] at h
        have hxt1 : X2 ω < tau1 a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 :=
          lt_of_lt_of_le hxt2s_unfold (min_le_left _ _)
        have hxb1 : X2 ω < b1 := lt_of_lt_of_le hxt2s_unfold (min_le_right _ _)
        have h21 := (sinr21_lt_iff_of_le_beta1 ha2.le hη.le hρ hρ1 hϖ hSI hσ2 hPS hloop ha hx2
          hxb1.le).mpr hxt1
        have h11 := (sinr11_lt_iff ha2.le hσ2 hPS ha' hx1).mpr hxth1
        exact ⟨⟨h21, h11⟩, hxb1.le⟩
    have hmeas_ae : P.real (E_B ∩ H_le) =
        P.real {ω | X2 ω < t2s ∧ X1 ω < theta1 a1 a2 σ2 P_S γth1} := by
      rw [measureReal_def, measureReal_def, measure_congr hae_eq]
    have hset_inter : {ω | X2 ω < t2s ∧ X1 ω < theta1 a1 a2 σ2 P_S γth1} =
        (X2 ⁻¹' Iio t2s) ∩ (X1 ⁻¹' Iio (theta1 a1 a2 σ2 P_S γth1)) := rfl
    have hind_mul : P.real ((X2 ⁻¹' Iio t2s) ∩ (X1 ⁻¹' Iio (theta1 a1 a2 σ2 P_S γth1))) =
        P.real (X2 ⁻¹' Iio t2s) * P.real (X1 ⁻¹' Iio (theta1 a1 a2 σ2 P_S γth1)) := by
      simp only [measureReal_def]
      rw [indepFun_iff_measure_inter_preimage_eq_mul.mp hX21 _ _ measurableSet_Iio
        measurableSet_Iio, ENNReal.toReal_mul]
    rw [hmeas_ae, hset_inter, hind_mul]
    change P.real {ω | X2 ω < t2s} * P.real {ω | X1 ω < theta1 a1 a2 σ2 P_S γth1} = _
    rw [measureReal_lt_of_hasLaw_gammaMeasure hk2 hr2 hX2 t2s,
      measureReal_lt_of_hasLaw_gammaMeasure hk1 hr1 hX1 (theta1 a1 a2 σ2 P_S γth1),
      chi3_def]
  -- Term 4: P.real (E_B ∩ H_gt) = chi4
  have hterm4 : P.real (E_B ∩ H_gt) =
      chi4 m N Ω2 Ω1 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 := by
    let b2 := beta2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1
    have heq : (E_B ∩ H_gt) =
        {ω | b1 < X2 ω ∧ X2 ω < b2 ∧ X1 ω < theta1 a1 a2 σ2 P_S γth1} := by
      ext ω
      simp only [E_B, H_gt, Set.mem_inter_iff, Set.mem_ofPred_eq]
      have hx2 : 0 ≤ X2 ω := frobeniusNormSq_nonneg (h2 ω)
      have hx1 : 0 ≤ X1 ω := frobeniusNormSq_nonneg (h1 ω)
      constructor
      · rintro ⟨⟨h21, h11⟩, hxgt⟩
        have hxb2 := (sinr21_lt_iff_of_gt_beta1 ha2.le hη.le hρ1 hϖ hSI hσ2 hPS hPth.le ha' hx2
          hxgt).mp h21
        have hxth1 := (sinr11_lt_iff ha2.le hσ2 hPS ha' hx1).mp h11
        exact ⟨hxgt, hxb2, hxth1⟩
      · rintro ⟨hxgt, hxb2, hxth1⟩
        have h21 := (sinr21_lt_iff_of_gt_beta1 ha2.le hη.le hρ1 hϖ hSI hσ2 hPS hPth.le ha' hx2
          hxgt).mpr hxb2
        have h11 := (sinr11_lt_iff ha2.le hσ2 hPS ha' hx1).mpr hxth1
        exact ⟨⟨h21, h11⟩, hxgt⟩
    have hset_inter : {ω | b1 < X2 ω ∧ X2 ω < b2 ∧ X1 ω < theta1 a1 a2 σ2 P_S γth1} =
        (X2 ⁻¹' Ioo b1 b2) ∩ (X1 ⁻¹' Iio (theta1 a1 a2 σ2 P_S γth1)) := by
      ext ω; simp [and_assoc]
    have hind_mul : P.real ((X2 ⁻¹' Ioo b1 b2) ∩ (X1 ⁻¹' Iio (theta1 a1 a2 σ2 P_S γth1))) =
        P.real (X2 ⁻¹' Ioo b1 b2) * P.real (X1 ⁻¹' Iio (theta1 a1 a2 σ2 P_S γth1)) := by
      simp only [measureReal_def]
      rw [indepFun_iff_measure_inter_preimage_eq_mul.mp hX21 _ _ measurableSet_Ioo
        measurableSet_Iio, ENNReal.toReal_mul]
    rw [heq, hset_inter, hind_mul]
    change P.real {ω | b1 < X2 ω ∧ X2 ω < b2} * P.real {ω | X1 ω < theta1 a1 a2 σ2 P_S γth1} = _
    rw [measureReal_lt_of_hasLaw_gammaMeasure hk1 hr1 hX1 (theta1 a1 a2 σ2 P_S γth1),
      chi4_def]
    congr 1
    rcases le_or_gt b1 b2 with hle | hlt
    · have hioo := measureReal_Ioo_of_hasLaw_gammaMeasure hk2 hr2 hX2 hle
      have hnonneg : 0 ≤ gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2) b2 -
          gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2) b1 :=
        sub_nonneg.mpr (gammaCDF_monotone _ hr2.le hle)
      exact hioo.trans (max_eq_right hnonneg).symm
    · have hioo := measureReal_Ioo_eq_zero_of_le (X := X2) (P := P) hlt.le
      have hnonpos : gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2) b2 -
          gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2) b1 ≤ 0 :=
        sub_nonpos.mpr (gammaCDF_monotone _ hr2.le hlt.le)
      exact hioo.trans (max_eq_left hnonpos).symm
  have hunion_eq : {ω |
      (γth1 < sinr21 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th (frobeniusNormSq (h2 ω)) ∧
        sinr1 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th
          (frobeniusNormSq (h2 ω)) (frobeniusNormSq (h1 ω)) (frobeniusNormSq (h0 ω)) < γth1) ∨
      (sinr21 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th (frobeniusNormSq (h2 ω)) < γth1 ∧
        sinr11 a1 a2 σ2 P_S (frobeniusNormSq (h1 ω)) < γth1)} = E_A ∪ E_B := rfl
  rw [hunion_eq, hsplit_AB, hEA_split, hEB_split, hterm1, hterm2, hterm3, hterm4,
    outageProbU1DLExact_def]
  ring

/-! ### Closed-form upper incomplete Gamma series for `X_{21}` (Eqs. (9)–(10)) -/

private lemma gamma_sub_sinr11_eq_shift_inv {a1 a2 σ2 P_S γth1 u : ℝ}
    (ha2 : a2 ≠ 0) (hPS : P_S ≠ 0) (hu : u ≠ 0) :
    γth1 - sinr11 a1 a2 σ2 P_S ((u - σ2) / (a2 * (P_S / 2))) =
      (γth1 - a1 / a2) + (a1 * σ2 / a2) * u⁻¹ := by
  rw [sinr11_def]
  have hden : a2 * (P_S / 2) * ((u - σ2) / (a2 * (P_S / 2))) + σ2 = u := by
    field_simp [ha2, hPS]
    ring
  rw [hden]
  field_simp [ha2, hPS, hu]
  ring

private lemma gammaPDFReal_shift_div_eq {k1 : ℕ} (hk1 : 1 ≤ k1) {r1 A σ2 u : ℝ}
    (hr1 : 0 < r1) (hA : 0 < A) (hu : σ2 ≤ u) :
    gammaPDFReal (k1 : ℝ) r1 ((u - σ2) / A) * A⁻¹ =
      ((r1 / A) ^ k1 / Real.Gamma (k1 : ℝ)) * Real.exp (r1 * σ2 / A) *
        (u - σ2) ^ (k1 - 1) * Real.exp (-((r1 / A) * u)) := by
  have hk1_pos : (0 : ℝ) < (k1 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hy_nonneg : 0 ≤ (u - σ2) / A := div_nonneg (sub_nonneg.mpr hu) hA.le
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg hy_nonneg]
  have hpow_y : ((u - σ2) / A) ^ ((k1 : ℝ) - 1) =
      (u - σ2) ^ (k1 - 1) / A ^ (k1 - 1) := by
    have hnat : ((k1 : ℝ) - 1) = ((k1 - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk1, Nat.cast_one]
    rw [hnat, Real.rpow_natCast, div_pow]
  have hexp_y : Real.exp (-(r1 * ((u - σ2) / A))) =
      Real.exp (r1 * σ2 / A) * Real.exp (-((r1 / A) * u)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp [hA.ne']
    ring
  have hpow_r : r1 ^ (k1 : ℝ) / A ^ (k1 - 1) * A⁻¹ = (r1 / A) ^ k1 := by
    rw [Real.rpow_natCast, div_pow]
    have hAk : A ^ (k1 - 1) * A = A ^ k1 := by
      cases k1 with
      | zero => omega
      | succ n => simp [pow_succ]
    field_simp [hA.ne']
    rw [hAk]
  rw [hpow_y, hexp_y]
  calc
    r1 ^ (k1 : ℝ) / Real.Gamma (k1 : ℝ) * ((u - σ2) ^ (k1 - 1) / A ^ (k1 - 1)) *
        (Real.exp (r1 * σ2 / A) * Real.exp (-((r1 / A) * u))) * A⁻¹
        = (r1 ^ (k1 : ℝ) / A ^ (k1 - 1) * A⁻¹) / Real.Gamma (k1 : ℝ) *
            Real.exp (r1 * σ2 / A) * (u - σ2) ^ (k1 - 1) * Real.exp (-((r1 / A) * u)) := by ring
    _ = ((r1 / A) ^ k1 / Real.Gamma (k1 : ℝ)) * Real.exp (r1 * σ2 / A) *
          (u - σ2) ^ (k1 - 1) * Real.exp (-((r1 / A) * u)) := by rw [hpow_r]

private lemma shifted_binom_product_eq_sum {k1 : ℕ} (hk1 : 1 ≤ k1) (n : ℕ) (σ2 c0 c1 u : ℝ)
    (hu : 0 < u) :
    (u - σ2) ^ (k1 - 1) * (c0 + c1 * u⁻¹) ^ n =
      ∑ k ∈ Finset.range (n + 1), ∑ t ∈ Finset.range k1,
        (n.choose k : ℝ) * ((k1 - 1).choose t : ℝ) *
          (-σ2) ^ (k1 - 1 - t) * c0 ^ (n - k) * c1 ^ k *
          u ^ ((t : ℝ) - (k : ℝ)) := by
  have h1 : (u - σ2) ^ (k1 - 1) =
      ∑ t ∈ Finset.range k1, ((k1 - 1).choose t : ℝ) * (-σ2) ^ (k1 - 1 - t) * u ^ t := by
    have hsub : k1 - 1 + 1 = k1 := Nat.sub_add_cancel hk1
    rw [sub_eq_add_neg, add_pow, hsub]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  have h2 : (c0 + c1 * u⁻¹) ^ n =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * c0 ^ (n - k) * c1 ^ k * u⁻¹ ^ k := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow]
    ring
  rw [h1, h2, Finset.sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hupow : u ^ t * u⁻¹ ^ k = u ^ ((t : ℝ) - (k : ℝ)) := by
    rw [inv_pow, ← div_eq_mul_inv, ← Real.rpow_natCast u t, ← Real.rpow_natCast u k,
      ← Real.rpow_sub hu]
  calc
    ((k1 - 1).choose t : ℝ) * (-σ2) ^ (k1 - 1 - t) * u ^ t *
        ((n.choose k : ℝ) * c0 ^ (n - k) * c1 ^ k * u⁻¹ ^ k)
        = (n.choose k : ℝ) * ((k1 - 1).choose t : ℝ) *
            (-σ2) ^ (k1 - 1 - t) * c0 ^ (n - k) * c1 ^ k * (u ^ t * u⁻¹ ^ k) := by ring
    _ = (n.choose k : ℝ) * ((k1 - 1).choose t : ℝ) *
          (-σ2) ^ (k1 - 1 - t) * c0 ^ (n - k) * c1 ^ k * u ^ ((t : ℝ) - (k : ℝ)) := by
        rw [hupow]

private lemma integral_u_rpow_mul_exp_neg_mul_exp_neg_div (t k p : ℕ)
    {u_lo u_hi α1 lam2 : ℝ} (hulo : 0 < u_lo) (hulohi : u_lo ≤ u_hi) (hlam2 : 0 < lam2) :
    ∫ u in u_lo..u_hi,
      u ^ ((t : ℝ) - (k : ℝ)) * Real.exp (-lam2 / u) *
        (((-1 : ℝ) ^ p / (p.factorial : ℝ)) * α1 ^ p * u ^ p) =
      ((-1 : ℝ) ^ p / (p.factorial : ℝ)) * α1 ^ p *
        (lam2 ^ (-((k : ℝ) - (t : ℝ) - (p : ℝ) - 1)) *
          (Real.upperIncompleteGamma ((k : ℝ) - (t : ℝ) - (p : ℝ) - 1) (lam2 * (1 / u_hi)) -
            Real.upperIncompleteGamma ((k : ℝ) - (t : ℝ) - (p : ℝ) - 1) (lam2 * (1 / u_lo)))) := by
  let phi2_idx : ℝ := (k : ℝ) - (t : ℝ) - (p : ℝ) - 1
  have hcongr : ∀ u ∈ uIcc u_lo u_hi,
      u ^ ((t : ℝ) - (k : ℝ)) * Real.exp (-lam2 / u) *
          (((-1 : ℝ) ^ p / (p.factorial : ℝ)) * α1 ^ p * u ^ p) =
        (((-1 : ℝ) ^ p / (p.factorial : ℝ)) * α1 ^ p) *
          (u ^ ((-phi2_idx) - 1) * Real.exp (-lam2 / u)) := by
    intro u hu
    rw [uIcc_of_le hulohi] at hu
    have hupos : 0 < u := hulo.trans_le hu.1
    have hpow : u ^ ((t : ℝ) - (k : ℝ)) * u ^ p = u ^ ((-phi2_idx) - 1) := by
      rw [← Real.rpow_natCast u p, ← Real.rpow_add hupos]
      congr 1
      dsimp [phi2_idx]
      ring
    calc
      u ^ ((t : ℝ) - (k : ℝ)) * Real.exp (-lam2 / u) *
          (((-1 : ℝ) ^ p / (p.factorial : ℝ)) * α1 ^ p * u ^ p)
          = (((-1 : ℝ) ^ p / (p.factorial : ℝ)) * α1 ^ p) *
              ((u ^ ((t : ℝ) - (k : ℝ)) * u ^ p) * Real.exp (-lam2 / u)) := by ring
      _ = (((-1 : ℝ) ^ p / (p.factorial : ℝ)) * α1 ^ p) *
            (u ^ ((-phi2_idx) - 1) * Real.exp (-lam2 / u)) := by rw [hpow]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    integral_rpow_mul_exp_neg_div (-phi2_idx) hulo hulohi hlam2]
  have hneg : -(-phi2_idx) = phi2_idx := neg_neg phi2_idx
  rw [hneg, one_div, one_div, ← div_eq_mul_inv, ← div_eq_mul_inv]

private lemma intervalIntegral_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, (∑ i ∈ s, f i) x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi, Pi.add_apply]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Exact closed-form incomplete-Gamma series representation for `X_{21}`
(repaired Eqs. (9)–(10), `\label{Equation18}`–`\label{Equation19}`, of `arXiv:2410.21020v1`). -/
theorem chi2X21Integral_eq_series {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {Ω1 Ω0 a1 a2 η σ2 P_S P_th γth1 : ℝ}
    (hΩ1 : 0 < Ω1) (hΩ0 : 0 < Ω0) (ha1 : 0 < a1) (ha2 : 0 < a2) (hη : 0 < η)
    (hσ2 : 0 < σ2) (hPS : 0 < P_S) (hPth : 0 < P_th) (hγ1 : 0 < γth1)
    (ha : a2 * γth1 < a1) :
    chi2X21Integral m N Ω1 Ω0 a1 a2 η σ2 P_S P_th γth1 =
      chi2X21Series m N Ω1 Ω0 a1 a2 η σ2 P_S P_th γth1 := by
  let k1 : ℕ := 2 * m * N
  let k0 : ℕ := m * N
  have hk1_ge : 1 ≤ k1 := by dsimp [k1]; nlinarith
  have hk0_ge : 1 ≤ k0 := by dsimp [k0]; nlinarith
  have hk1_pos : (0 : ℝ) < (k1 : ℝ) := Nat.cast_pos.mpr hk1_ge
  have hk0_pos : (0 : ℝ) < (k0 : ℝ) := Nat.cast_pos.mpr hk0_ge
  let r1 : ℝ := m / Ω1
  let r0 : ℝ := m / Ω0
  have hr1 : 0 < r1 := div_pos (by exact_mod_cast (by omega : 0 < m)) hΩ1
  have hr0 : 0 < r0 := div_pos (by exact_mod_cast (by omega : 0 < m)) hΩ0
  let th1 : ℝ := theta1 a1 a2 σ2 P_S γth1
  have hth1 : 0 < th1 := theta1_pos hσ2 hPS hγ1 ha
  let c_eh : ℝ := σ2 / (η * P_th)
  have hc_eh : 0 < c_eh := div_pos hσ2 (mul_pos hη hPth)
  let z : ℝ → ℝ := fun y ↦ c_eh * (γth1 - sinr11 a1 a2 σ2 P_S y)
  have hz_cont : ContinuousOn z (Icc 0 th1) := by
    dsimp [z]
    exact continuousOn_const.mul
      (continuousOn_const.sub ((continuousOn_sinr11 (a1 := a1) ha2.le hσ2 hPS).mono
        Icc_subset_Ici_self))
  have hz_nonneg : ∀ y ∈ Icc 0 th1, 0 ≤ z y := fun y hy ↦
    mul_nonneg hc_eh.le
      (sub_nonneg.mpr (sinr11_le_gamma1_of_le_theta1 ha2.le hσ2 hPS ha hy.1 hy.2))
  -- Step 1: Expand `gammaCDF k0 r0 (z y)` via `gammaCDF_nat_eq`
  have hstep1 :
      chi2X21Integral m N Ω1 Ω0 a1 a2 η σ2 P_S P_th γth1 =
        gammaCDF (k1 : ℝ) r1 th1 -
          ∑ n ∈ Finset.range k0, (1 / (n.factorial : ℝ)) *
            ∫ y in (0 : ℝ)..th1,
              gammaPDFReal (k1 : ℝ) r1 y * Real.exp (-(r0 * z y)) * (r0 * z y) ^ n := by
    rw [chi2X21Integral_def]
    dsimp only
    change ∫ y in (0 : ℝ)..th1, gammaPDFReal (k1 : ℝ) r1 y * gammaCDF (k0 : ℝ) r0 (z y) = _
    have hcongr : ∀ y ∈ uIcc 0 th1,
        gammaPDFReal (k1 : ℝ) r1 y * gammaCDF (k0 : ℝ) r0 (z y) =
          gammaPDFReal (k1 : ℝ) r1 y -
            ∑ n ∈ Finset.range k0, (1 / (n.factorial : ℝ)) *
              (gammaPDFReal (k1 : ℝ) r1 y * Real.exp (-(r0 * z y)) * (r0 * z y) ^ n) := by
      intro y hy
      rw [uIcc_of_le hth1.le] at hy
      rw [gammaCDF_nat_eq hk0_ge hr0.le (hz_nonneg y hy)]
      have hmul : gammaPDFReal (k1 : ℝ) r1 y *
          (1 - Real.exp (-(r0 * z y)) * ∑ n ∈ Finset.range k0, (r0 * z y) ^ n / (n.factorial : ℝ)) =
          gammaPDFReal (k1 : ℝ) r1 y -
            ∑ n ∈ Finset.range k0, (1 / (n.factorial : ℝ)) *
              (gammaPDFReal (k1 : ℝ) r1 y * Real.exp (-(r0 * z y)) * (r0 * z y) ^ n) := by
        rw [mul_sub, mul_one, ← mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr (M := ℝ) (s₁ := Finset.range k0) rfl fun n _ ↦ ?_
        ring
      exact hmul
    rw [intervalIntegral.integral_congr hcongr]
    have hint_pdf : IntervalIntegrable (gammaPDFReal (k1 : ℝ) r1) volume 0 th1 :=
      (TauCeti.Probability.integrable_gammaPDFReal hk1_pos hr1).intervalIntegrable
    have hint_term : ∀ n ∈ Finset.range k0,
        IntervalIntegrable (fun y ↦ (1 / (n.factorial : ℝ)) *
          (gammaPDFReal (k1 : ℝ) r1 y * Real.exp (-(r0 * z y)) * (r0 * z y) ^ n)) volume 0 th1 := by
      intro n _
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hth1.le]
      have hmeas_g : Measurable (fun y : ℝ ↦ (1 / (n.factorial : ℝ)) *
          (gammaPDFReal (k1 : ℝ) r1 y * Real.exp (-(r0 * z y)) * (r0 * z y) ^ n)) := by
        dsimp [z]
        simp only [sinr11_def]
        fun_prop
      let M_n : ℝ := (1 / (n.factorial : ℝ)) * (r0 * (c_eh * γth1)) ^ n
      have hM_nn : 0 ≤ M_n := by dsimp [M_n]; positivity
      refine ((TauCeti.Probability.integrable_gammaPDFReal hk1_pos hr1).integrableOn.mul_const
        M_n).mono' hmeas_g.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have hzy_nn : 0 ≤ z y := hz_nonneg y ⟨hy.1.le, hy.2⟩
      have hzy_le : z y ≤ c_eh * γth1 := by
        dsimp [z]
        have hs11_nn : 0 ≤ sinr11 a1 a2 σ2 P_S y := by
          have hy0 : 0 < y := hy.1
          rw [sinr11_def]
          exact div_nonneg (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left (by linarith) hc_eh.le
      have hterm_nn : 0 ≤ (1 / (n.factorial : ℝ)) *
          (gammaPDFReal (k1 : ℝ) r1 y * Real.exp (-(r0 * z y)) * (r0 * z y) ^ n) :=
        mul_nonneg (by positivity) (mul_nonneg
          (mul_nonneg (gammaPDFReal_nonneg hk1_pos hr1 y) (Real.exp_nonneg _))
          (pow_nonneg (mul_nonneg hr0.le hzy_nn) n))
      rw [Real.norm_of_nonneg hterm_nn]
      calc
        (1 / (n.factorial : ℝ)) *
            (gammaPDFReal (k1 : ℝ) r1 y * Real.exp (-(r0 * z y)) * (r0 * z y) ^ n)
            ≤ (1 / (n.factorial : ℝ)) *
                (gammaPDFReal (k1 : ℝ) r1 y * 1 * (r0 * (c_eh * γth1)) ^ n) := by
              have hexp_le : Real.exp (-(r0 * z y)) ≤ 1 :=
                Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr0.le hzy_nn))
              have h1 : gammaPDFReal (k1 : ℝ) r1 y * Real.exp (-(r0 * z y)) ≤
                  gammaPDFReal (k1 : ℝ) r1 y * 1 :=
                mul_le_mul_of_nonneg_left hexp_le (gammaPDFReal_nonneg hk1_pos hr1 y)
              refine mul_le_mul_of_nonneg_left (mul_le_mul
                h1
                (pow_le_pow_left₀ (mul_nonneg hr0.le hzy_nn)
                  (mul_le_mul_of_nonneg_left hzy_le hr0.le) n)
                (pow_nonneg (mul_nonneg hr0.le hzy_nn) n)
                (mul_nonneg (gammaPDFReal_nonneg hk1_pos hr1 y) zero_le_one)) (by positivity)
        _ = gammaPDFReal (k1 : ℝ) r1 y * M_n := by dsimp [M_n]; ring
    have hsum_fn : ∀ x : ℝ,
        (∑ n ∈ Finset.range k0, (1 / (n.factorial : ℝ)) *
          (gammaPDFReal (k1 : ℝ) r1 x * Real.exp (-(r0 * z x)) * (r0 * z x) ^ n)) =
        (∑ n ∈ Finset.range k0, fun y : ℝ ↦ (1 / (n.factorial : ℝ)) *
          (gammaPDFReal (k1 : ℝ) r1 y * Real.exp (-(r0 * z y)) * (r0 * z y) ^ n)) x :=
      fun x ↦ (Finset.sum_apply x (Finset.range k0) (fun n y ↦ (1 / (n.factorial : ℝ)) *
        (gammaPDFReal (k1 : ℝ) r1 y * Real.exp (-(r0 * z y)) * (r0 * z y) ^ n))).symm
    simp_rw [hsum_fn]
    rw [intervalIntegral.integral_sub hint_pdf (IntervalIntegrable.sum (Finset.range k0) hint_term),
      intervalIntegral_sum (Finset.range k0) hint_term,
      integral_gammaPDFReal hk1_pos hr1 hth1.le,
      gammaCDF_of_nonpos hr1.le le_rfl, sub_zero]
    congr 1
    refine Finset.sum_congr (M := ℝ) (s₁ := Finset.range k0) rfl fun n _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
  -- Step 2: Change variables `u = A * y + σ2` where `A = a2 * (P_S / 2)`
  let A : ℝ := a2 * (P_S / 2)
  have hA : 0 < A := by positivity
  let u_lo : ℝ := σ2
  let u_hi : ℝ := A * th1 + σ2
  have hulo : 0 < u_lo := hσ2
  have hulohi : u_lo ≤ u_hi := by dsimp [u_lo, u_hi]; linarith [mul_pos hA hth1]
  let α1 : ℝ := 2 * m / (a2 * P_S * Ω1)
  have hα1 : 0 < α1 := by positivity
  have hr1_div_A : r1 / A = α1 := by
    dsimp [r1, A, α1]
    field_simp [ha2.ne', hPS.ne', hΩ1.ne']
  let lam2 : ℝ := m * σ2 ^ 2 * a1 / (η * P_th * Ω0 * a2)
  have hlam2 : 0 < lam2 := by positivity
  let c_num : ℝ := m * σ2 / (η * P_th * Ω0)
  have hc_num : 0 < c_num := by positivity
  let c0 : ℝ := γth1 - a1 / a2
  let c1 : ℝ := a1 * σ2 / a2
  have hstep2 : ∀ n : ℕ,
      ∫ y in (0 : ℝ)..th1,
        gammaPDFReal (k1 : ℝ) r1 y * Real.exp (-(r0 * z y)) * (r0 * z y) ^ n =
      ((2 * m / (a2 * P_S * Ω1)) ^ (2 * m * N) / Real.Gamma ((2 * m * N : ℕ) : ℝ)) *
        Real.exp (2 * m * σ2 / (a2 * P_S * Ω1)) *
        Real.exp (-(m * σ2 * (γth1 - a1 / a2) / (η * P_th * Ω0))) *
        c_num ^ n *
        ∫ u in u_lo..u_hi,
          (u - σ2) ^ (k1 - 1) * (c0 + c1 * u⁻¹) ^ n *
            Real.exp (-lam2 / u) * Real.exp (-(α1 * u)) := by
    intro n
    let g_u : ℝ → ℝ := fun u ↦
      gammaPDFReal (k1 : ℝ) r1 ((u - σ2) / A) *
        Real.exp (-(r0 * z ((u - σ2) / A))) * (r0 * z ((u - σ2) / A)) ^ n
    have hcomp : ∀ y : ℝ,
        gammaPDFReal (k1 : ℝ) r1 y * Real.exp (-(r0 * z y)) * (r0 * z y) ^ n =
          g_u (A * y + σ2) := by
      intro y
      have hy_eq : (A * y + σ2 - σ2) / A = y := by
        rw [add_sub_cancel_right, mul_div_cancel_left₀ y hA.ne']
      dsimp [g_u]
      rw [hy_eq]
    have hcov : ∫ y in (0 : ℝ)..th1, g_u (A * y + σ2) =
        A⁻¹ * ∫ u in u_lo..u_hi, g_u u := by
      have h0 : A * 0 + σ2 = u_lo := by dsimp [u_lo]; ring
      have h1 : A * th1 + σ2 = u_hi := rfl
      rw [intervalIntegral.integral_comp_mul_add g_u hA.ne' σ2, h0, h1, smul_eq_mul]
    have hcongr_u : ∀ u ∈ uIcc u_lo u_hi,
        A⁻¹ * g_u u =
          ((2 * m / (a2 * P_S * Ω1)) ^ (2 * m * N) / Real.Gamma ((2 * m * N : ℕ) : ℝ)) *
            Real.exp (2 * m * σ2 / (a2 * P_S * Ω1)) *
            Real.exp (-(m * σ2 * (γth1 - a1 / a2) / (η * P_th * Ω0))) *
            c_num ^ n *
            ((u - σ2) ^ (k1 - 1) * (c0 + c1 * u⁻¹) ^ n *
              Real.exp (-lam2 / u) * Real.exp (-(α1 * u))) := by
      intro u hu
      rw [uIcc_of_le hulohi] at hu
      have hupos : 0 < u := hulo.trans_le hu.1
      have hpdf := gammaPDFReal_shift_div_eq hk1_ge hr1 hA hu.1
      rw [hr1_div_A] at hpdf
      have hsinr : γth1 - sinr11 a1 a2 σ2 P_S ((u - σ2) / A) = c0 + c1 * u⁻¹ := by
        dsimp [A, c0, c1]
        exact gamma_sub_sinr11_eq_shift_inv ha2.ne' hPS.ne' hupos.ne'
      have hrz : r0 * z ((u - σ2) / A) = c_num * (c0 + c1 * u⁻¹) := by
        dsimp [z]
        rw [hsinr]
        dsimp [r0, c_eh, c_num]
        field_simp [hΩ0.ne', hη.ne', hPth.ne']
      have hexp_rz : Real.exp (-(r0 * z ((u - σ2) / A))) =
          Real.exp (-(m * σ2 * (γth1 - a1 / a2) / (η * P_th * Ω0))) *
            Real.exp (-lam2 / u) := by
        rw [hrz, ← Real.exp_add]
        congr 1
        dsimp [c_num, c0, c1, lam2]
        field_simp [hη.ne', hPth.ne', hΩ0.ne', ha2.ne', hupos.ne']
        ring
      have hrzn : (r0 * z ((u - σ2) / A)) ^ n = c_num ^ n * (c0 + c1 * u⁻¹) ^ n := by
        rw [hrz, mul_pow]
      dsimp [g_u]
      have hrew : A⁻¹ * (gammaPDFReal (k1 : ℝ) r1 ((u - σ2) / A) *
            Real.exp (-(r0 * z ((u - σ2) / A))) * (r0 * z ((u - σ2) / A)) ^ n) =
          (gammaPDFReal (k1 : ℝ) r1 ((u - σ2) / A) * A⁻¹) *
            Real.exp (-(r0 * z ((u - σ2) / A))) * (r0 * z ((u - σ2) / A)) ^ n := by ring
      rw [hrew, hpdf, hexp_rz, hrzn]
      dsimp [k1, r1, A, α1, u_lo]
      field_simp [ha2.ne', hPS.ne', hΩ1.ne']
    simp_rw [hcomp]
    rw [hcov, ← intervalIntegral.integral_const_mul, intervalIntegral.integral_congr hcongr_u,
      intervalIntegral.integral_const_mul]
  -- Step 3: Expand the polynomial, inverse-polynomial, and exponential series in `u`
  have hstep3 : ∀ n : ℕ,
      ∫ u in u_lo..u_hi,
        (u - σ2) ^ (k1 - 1) * (c0 + c1 * u⁻¹) ^ n *
          Real.exp (-lam2 / u) * Real.exp (-(α1 * u)) =
      ∑ k ∈ Finset.range (n + 1), ∑ t ∈ Finset.range k1, ∑' p : ℕ,
        (n.choose k : ℝ) * ((k1 - 1).choose t : ℝ) *
          (-σ2) ^ (k1 - 1 - t) * ((-1 : ℝ) ^ p / (p.factorial : ℝ)) *
          α1 ^ p * c0 ^ (n - k) * c1 ^ k *
          (lam2 ^ (-((k : ℝ) - (t : ℝ) - (p : ℝ) - 1)) *
            (Real.upperIncompleteGamma ((k : ℝ) - (t : ℝ) - (p : ℝ) - 1) (lam2 * (1 / u_hi)) -
              Real.upperIncompleteGamma ((k : ℝ) - (t : ℝ) - (p : ℝ) - 1)
                (lam2 * (1 / u_lo)))) := by
    intro n
    have hexp_u : ∀ u : ℝ, Real.exp (-(α1 * u)) =
        ∑' p : ℕ, ((-1 : ℝ) ^ p / (p.factorial : ℝ)) * α1 ^ p * u ^ p := by
      intro u
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ) (𝔸 := ℝ)]
      refine tsum_congr fun p ↦ ?_
      have hneg : (-(α1 * u)) ^ p = (-1 : ℝ) ^ p * α1 ^ p * u ^ p := by
        calc (-(α1 * u)) ^ p = ((-1 : ℝ) * (α1 * u)) ^ p := by ring_nf
          _ = (-1 : ℝ) ^ p * (α1 * u) ^ p := mul_pow _ _ _
          _ = (-1 : ℝ) ^ p * α1 ^ p * u ^ p := by rw [mul_pow]; ring
      rw [smul_eq_mul, hneg]
      ring
    have hcongr_sum : ∀ u ∈ uIcc u_lo u_hi,
        (u - σ2) ^ (k1 - 1) * (c0 + c1 * u⁻¹) ^ n *
            Real.exp (-lam2 / u) * Real.exp (-(α1 * u)) =
          ∑ k ∈ Finset.range (n + 1), ∑ t ∈ Finset.range k1,
            ((n.choose k : ℝ) * ((k1 - 1).choose t : ℝ) *
              (-σ2) ^ (k1 - 1 - t) * c0 ^ (n - k) * c1 ^ k) *
              (u ^ ((t : ℝ) - (k : ℝ)) * Real.exp (-lam2 / u) * Real.exp (-(α1 * u))) := by
      intro u hu
      rw [uIcc_of_le hulohi] at hu
      have hupos : 0 < u := hulo.trans_le hu.1
      rw [shifted_binom_product_eq_sum hk1_ge n σ2 c0 c1 u hupos,
        Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr (M := ℝ) (s₁ := Finset.range (n + 1)) rfl fun k _ ↦ ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr (M := ℝ) (s₁ := Finset.range k1) rfl fun t _ ↦ ?_
      ring
    rw [intervalIntegral.integral_congr hcongr_sum]
    have hint_inner : ∀ k ∈ Finset.range (n + 1), ∀ t ∈ Finset.range k1,
        IntervalIntegrable (fun u : ℝ ↦
          ((n.choose k : ℝ) * ((k1 - 1).choose t : ℝ) *
            (-σ2) ^ (k1 - 1 - t) * c0 ^ (n - k) * c1 ^ k) *
            (u ^ ((t : ℝ) - (k : ℝ)) * Real.exp (-lam2 / u) * Real.exp (-(α1 * u))))
          volume u_lo u_hi := by
      intro k _ t _
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hulohi]
      intro u hu
      have hupos : 0 < u := hulo.trans_le hu.1
      have hcont_at : ContinuousAt (fun x : ℝ ↦
          ((n.choose k : ℝ) * ((k1 - 1).choose t : ℝ) *
            (-σ2) ^ (k1 - 1 - t) * c0 ^ (n - k) * c1 ^ k) *
            (x ^ ((t : ℝ) - (k : ℝ)) * Real.exp (-lam2 / x) * Real.exp (-(α1 * x)))) u :=
        continuousAt_const.mul
          (((continuousAt_rpow_const u _ (Or.inl hupos.ne')).mul
            ((continuousAt_const.div continuousAt_id hupos.ne').rexp)).mul
            ((continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousAt))
      exact hcont_at.continuousWithinAt
    have hsum_u : ∀ x : ℝ,
        (∑ k ∈ Finset.range (n + 1), ∑ t ∈ Finset.range k1,
          ((n.choose k : ℝ) * ((k1 - 1).choose t : ℝ) *
            (-σ2) ^ (k1 - 1 - t) * c0 ^ (n - k) * c1 ^ k) *
            (x ^ ((t : ℝ) - (k : ℝ)) * Real.exp (-lam2 / x) * Real.exp (-(α1 * x)))) =
        (∑ k ∈ Finset.range (n + 1), fun u : ℝ ↦ ∑ t ∈ Finset.range k1,
          ((n.choose k : ℝ) * ((k1 - 1).choose t : ℝ) *
            (-σ2) ^ (k1 - 1 - t) * c0 ^ (n - k) * c1 ^ k) *
            (u ^ ((t : ℝ) - (k : ℝ)) * Real.exp (-lam2 / u) * Real.exp (-(α1 * u)))) x :=
      fun x ↦ (Finset.sum_apply x (Finset.range (n + 1)) (fun k u ↦ ∑ t ∈ Finset.range k1,
        ((n.choose k : ℝ) * ((k1 - 1).choose t : ℝ) *
          (-σ2) ^ (k1 - 1 - t) * c0 ^ (n - k) * c1 ^ k) *
          (u ^ ((t : ℝ) - (k : ℝ)) * Real.exp (-lam2 / u) * Real.exp (-(α1 * u))))).symm
    simp_rw [hsum_u]
    have hsum_int_u := intervalIntegral_sum (Finset.range (n + 1)) fun k hk ↦
      IntervalIntegrable.sum (Finset.range k1) (hint_inner k hk)
    have hfn_eq : ∀ k : ℕ, (fun u : ℝ ↦ ∑ t ∈ Finset.range k1,
        ((n.choose k : ℝ) * ((k1 - 1).choose t : ℝ) *
          (-σ2) ^ (k1 - 1 - t) * c0 ^ (n - k) * c1 ^ k) *
          (u ^ ((t : ℝ) - (k : ℝ)) * Real.exp (-lam2 / u) * Real.exp (-(α1 * u)))) =
      (∑ t ∈ Finset.range k1, fun u : ℝ ↦
        ((n.choose k : ℝ) * ((k1 - 1).choose t : ℝ) *
          (-σ2) ^ (k1 - 1 - t) * c0 ^ (n - k) * c1 ^ k) *
          (u ^ ((t : ℝ) - (k : ℝ)) * Real.exp (-lam2 / u) * Real.exp (-(α1 * u)))) := by
      intro k; ext u; simp
    simp_rw [hfn_eq]
    rw [hsum_int_u]
    refine Finset.sum_congr (M := ℝ) (s₁ := Finset.range (n + 1)) rfl fun k hk ↦ ?_
    have hsum_int_t := intervalIntegral_sum (Finset.range k1) (hint_inner k hk)
    rw [hsum_int_t]
    refine Finset.sum_congr (M := ℝ) (s₁ := Finset.range k1) rfl fun t ht ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    let term : ℕ → ℝ → ℝ := fun p u ↦
      u ^ ((t : ℝ) - (k : ℝ)) * Real.exp (-lam2 / u) *
        (((-1 : ℝ) ^ p / (p.factorial : ℝ)) * α1 ^ p * u ^ p)
    have hcongr_p : ∀ u ∈ uIcc u_lo u_hi,
        u ^ ((t : ℝ) - (k : ℝ)) * Real.exp (-lam2 / u) * Real.exp (-(α1 * u)) =
          ∑' p : ℕ, term p u := by
      intro u _
      rw [hexp_u u, ← tsum_mul_left]
    rw [intervalIntegral.integral_congr hcongr_p]
    have hterm_int : ∀ p : ℕ, IntervalIntegrable (term p) volume u_lo u_hi := by
      intro p
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hulohi]
      intro u hu
      have hupos : 0 < u := hulo.trans_le hu.1
      have hcont_at : ContinuousAt (term p) u :=
        ((continuousAt_rpow_const u _ (Or.inl hupos.ne')).mul
          ((continuousAt_const.div continuousAt_id hupos.ne').rexp)).mul
          (continuousAt_const.mul (continuous_pow p).continuousAt)
      exact hcont_at.continuousWithinAt
    let M0 : ℝ := max (u_lo ^ ((t : ℝ) - (k : ℝ))) (u_hi ^ ((t : ℝ) - (k : ℝ)))
    have hM0_nonneg : 0 ≤ M0 :=
      le_max_of_le_left (Real.rpow_nonneg hulo.le _)
    have hbound : ∀ p : ℕ, ∀ u ∈ uIcc u_lo u_hi,
        |term p u| ≤ M0 * ((α1 * u_hi) ^ p / (p.factorial : ℝ)) := by
      intro p u hu
      rw [uIcc_of_le hulohi] at hu
      have hupos : 0 < u := hulo.trans_le hu.1
      have hexp_le : Real.exp (-lam2 / u) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam2.le) hupos.le)
      have hrpow_le : u ^ ((t : ℝ) - (k : ℝ)) ≤ M0 := by
        rcases le_or_gt 0 ((t : ℝ) - (k : ℝ)) with hexp_sign | hexp_sign
        · exact (Real.rpow_le_rpow hupos.le hu.2 hexp_sign).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_nonpos hulo hu.1 hexp_sign.le).trans (le_max_left _ _)
      have hup_le : u ^ p ≤ u_hi ^ p := pow_le_pow_left₀ hupos.le hu.2 p
      dsimp [term]
      rw [abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg hupos.le _),
        abs_of_nonneg (Real.exp_nonneg _),
        abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_nonneg (pow_nonneg hα1.le p),
        abs_of_nonneg (pow_nonneg hupos.le p),
        mul_pow]
      have h1 : u ^ ((t : ℝ) - (k : ℝ)) * Real.exp (-lam2 / u) ≤ M0 :=
        (mul_le_of_le_one_right (Real.rpow_nonneg hupos.le _) hexp_le).trans hrpow_le
      have h2 : 1 / (p.factorial : ℝ) * α1 ^ p * u ^ p ≤
          (α1 ^ p * u_hi ^ p) / (p.factorial : ℝ) := by
        rw [mul_assoc, one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hup_le (pow_nonneg hα1.le p)) (Nat.cast_nonneg _)
      exact mul_le_mul h1 h2 (by positivity) hM0_nonneg
    have hsum_bound : Summable (fun p : ℕ ↦ M0 * ((α1 * u_hi) ^ p / (p.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial (α1 * u_hi)).mul_left M0
    have hlint_le : ∀ p : ℕ, ∫⁻ u in Ioc u_lo u_hi, ‖term p u‖ₑ ≤
        ENNReal.ofReal (M0 * ((α1 * u_hi) ^ p / (p.factorial : ℝ))) * volume (Ioc u_lo u_hi) := by
      intro p
      calc
        ∫⁻ u in Ioc u_lo u_hi, ‖term p u‖ₑ
            ≤ ∫⁻ _ in Ioc u_lo u_hi,
                ENNReal.ofReal (M0 * ((α1 * u_hi) ^ p / (p.factorial : ℝ))) := by
              refine setLIntegral_mono' measurableSet_Ioc fun u hu ↦ ?_
              rw [Real.eNorm_eq_ofReal_abs]
              exact ENNReal.ofReal_le_ofReal
                (hbound p u (uIcc_of_le hulohi ▸ Ioc_subset_Icc_self hu))
        _ = ENNReal.ofReal (M0 * ((α1 * u_hi) ^ p / (p.factorial : ℝ))) *
              volume (Ioc u_lo u_hi) := setLIntegral_const _ _
    have htsum_ne_top : (∑' p : ℕ, ∫⁻ u in Ioc u_lo u_hi, ‖term p u‖ₑ) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hlint_le)
      rw [ENNReal.tsum_mul_right,
        ← ENNReal.ofReal_tsum_of_nonneg (fun p ↦ by positivity) hsum_bound,
        Real.volume_Ioc]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    simp_rw [intervalIntegral.integral_of_le hulohi]
    rw [MeasureTheory.integral_tsum (fun p ↦ (hterm_int p).1.1) htsum_ne_top, ← tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    dsimp [term]
    rw [← intervalIntegral.integral_of_le hulohi,
      integral_u_rpow_mul_exp_neg_mul_exp_neg_div t k p hulo hulohi hlam2]
    ring
  rw [hstep1, chi2X21Series_def]
  dsimp only
  congr 1
  simp_rw [hstep2, hstep3]
  rw [Finset.mul_sum]
  refine Finset.sum_congr (M := ℝ) (s₁ := Finset.range k0) rfl fun n _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  conv_rhs => rw [Finset.mul_sum]
  refine Finset.sum_congr (M := ℝ) (s₁ := Finset.range (n + 1)) rfl fun k _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  conv_rhs => rw [Finset.mul_sum]
  refine Finset.sum_congr (M := ℝ) (s₁ := Finset.range k1) rfl fun t _ ↦ ?_
  rw [← tsum_mul_left, ← tsum_mul_left]
  conv_rhs => rw [← tsum_mul_left]
  refine tsum_congr fun p ↦ ?_
  dsimp [k0, k1, c_num, α1, c0, c1, lam2, u_lo, u_hi, A, th1]
  have hfac : ((n.factorial : ℝ) * (p.factorial : ℝ)) ≠ 0 := by positivity
  field_simp [hfac]

end Papers.arxiv_2410_21020

end
