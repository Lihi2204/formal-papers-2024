module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Muolo, Anthony Hastir, Hiroya
   Nakao, "Stabilization of hyperbolic reaction-diffusion systems on directed networks through
   the generalized Routh-Hurwitz criterion for complex polynomials", arXiv:2404.16252,
   https://arxiv.org/abs/2404.16252, DOI: https://doi.org/10.23919/SICEISCS60954.2024.10505754.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_16252.NetworkReactionDiffusion
public import PaperLib.Analysis.ODE.ComplexQuarticHurwitz

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Generalized Routh-Hurwitz Criterion for Hyperbolic Reaction-Diffusion Modes

Formalization of Section 3 and Section 4 of Muolo, Hastir,
and Nakao (`arXiv:2404.16252`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Section 3 stability criterion and repaired invariants**:
  - `modeEpsilon`, `modeUpsilon`, `modeAlpha`, `modeBeta`, `modeGamma`, `modeEta`, `modeDelta`.
  - `modeMainPoly_eq_complexQuartic`, `modeAlpha_eq_rhA22`, `modeBeta_eq_rhB32`,
    `modeGamma_eq_rhA33`, `modeEta_eq_rhB43`, `modeDelta_eq_rhA44`.
  - `isComplexHurwitz_modeMainPoly_iff`,
    `isHurwitzStable_hyperbolicRDLinearization_routhHurwitz_iff`,
    `exists_ball_localExpDecay_hyperbolicRD_routhHurwitz`.
- **Section 4 Brusselator model and benchmark witnesses**:
  - `brusselatorF`, `brusselatorG`, `brusselatorEqU`, `brusselatorEqV`,
    `brusselatorF_eq_zero`, `brusselatorG_eq_zero`, `brusselator_eq_zero_iff`,
    `hasFDerivAt_brusselatorF`, `hasFDerivAt_brusselatorG`,
    `brusselatorIsolatedJacobian_isHurwitzStable_iff`.
  - `directedCycle4Matrix`, `undirectedCycle4Matrix`,
    `aeval_charpoly_directedCycle4_iff`, `aeval_charpoly_undirectedCycle4_iff`,
    `directedCycle4_brusselator_stabilization_and_destabilization_witness`.
  - `directedCycle4Blowup3Digraph`, `brusselatorFig1_symmetric_isHurwitzStable`,
    `brusselatorFig1_directedCycle4Blowup3_not_isHurwitzStable`.
- **Source discrepancy counterexamples**:
  - `sourceCoeffA3`, `sourceCoeffA4`, `sourceCoeffB4`, `sourceUpsilon`, `sourceCondiThree`,
    `sourceBrusselatorF`, `source_errata_counterexamples`.

## Source correspondence

- Source file: `SICE_ISCS.tex`:
  - Section 3: Table `\label{tab:Table_RH_Gen_4}` and the quartic stability
    proposition correspond to
    `modeUpsilon`, `modeAlpha`, `modeBeta`, `modeGamma`, `modeEta`, `modeDelta`, and
    `isComplexHurwitz_modeMainPoly_iff` (via `Polynomial.isComplexHurwitz_complexQuartic_iff`).
  - Section 4: Eq. `\label{eq:bruss}` and `\label{eq:hyp_bruss}` correspond to
    `brusselatorF`, `brusselatorG`, `brusselatorEqU`, `brusselatorEqV`, `brusselator_eq_zero_iff`,
    `brusselatorIsolatedJacobian_isHurwitzStable_iff`, the directed 4-cycle Brusselator
    stabilization / inertia-destabilization witness
    `directedCycle4_brusselator_stabilization_and_destabilization_witness`, and the symmetric vs.
    directed stability witness at the Figure 1 parameter configuration
    (`brusselatorFig1_symmetric_isHurwitzStable`,
    `brusselatorFig1_directedCycle4Blowup3_not_isHurwitzStable`).

## Formalization Notes

- In Eq. `\label{Main_Poly}`, `a_3` has sign flips on `f_u` and `(D_u + D_v) \Lambda_{\mathrm{Re}}`,
  `a_4` has `+ (\Lambda_{\mathrm{Im}})^2` instead of `- (\Lambda_{\mathrm{Im}})^2`, and `b_4` omits
  the factor `2` on `D_u D_v \Lambda_{\mathrm{Re}} \Lambda_{\mathrm{Im}}`.
- In Section 3's proposition:
  1. `\label{Condi_One}` and its proof use `\Lambda_{\mathrm{Im}}^\alpha (D_u + D_v)^2` instead of
     `(\Lambda_{\mathrm{Im}}^\alpha)^2 (\tau_u D_v + \tau_v D_u)^2` (since `b_2 = -\varepsilon
     \Lambda_{\mathrm{Im}}^\alpha (\tau_u D_v + \tau_v D_u)`).
  2. `\label{Condi_Three}` omits `\eta` twice (writing `\gamma \beta - \alpha` instead of
     `\gamma \beta - \alpha \eta` and dropping the factor `\eta` multiplying the `b_4^{(3)}`
     bracket) and writes `a_1^2 b_4` instead of `a_1^2 a_4` inside the `\eta` bracket.
- In Section 4 Eq. `\label{eq:bruss}` and `\label{eq:hyp_bruss}`, `f(u, v) = 1 - (b - 1)u +
  c u^2 v` is written instead of `1 - (b + 1)u + c u^2 v` (so `(1, b/c)` evaluates to `2` rather
  than `0`, whereas the reported fixed point `(1, b/c)` and Jacobian correspond to
  `1 - (b + 1)u + c u^2 v`).
-/

@[expose] public section

open Matrix Polynomial

namespace Papers.arxiv_2404_16252

/-! ### 1. Section 3 Generalized Routh-Hurwitz Invariants for `modeMainPoly` -/

section GeneralizedRouthHurwitzMode

/-- Inverse inertia product `ε = (τ_u * τ_v)⁻¹`. -/
noncomputable def modeEpsilon (τ_u τ_v : ℝ) : ℝ := (τ_u * τ_v)⁻¹

theorem modeEpsilon_def (τ_u τ_v : ℝ) : modeEpsilon τ_u τ_v = (τ_u * τ_v)⁻¹ := rfl

/-- First generalized Routh-Hurwitz stability invariant `υ` for `modeMainPoly`, using the
imaginary-part damping term `Λ.im ^ 2 * (τ_u * D_v + τ_v * D_u) ^ 2`. -/
noncomputable def modeUpsilon (f_u g_v D_u D_v τ_u τ_v : ℝ) (Λ : ℂ) : ℝ :=
  modeEpsilon τ_u τ_v * (τ_u + τ_v) *
      (τ_u + τ_v - g_v * τ_u ^ 2 - f_u * τ_v ^ 2 -
        τ_u ^ 2 * D_v * Λ.re - τ_v ^ 2 * D_u * Λ.re) -
    Λ.im ^ 2 * (τ_u * D_v + τ_v * D_u) ^ 2

theorem modeUpsilon_def (f_u g_v D_u D_v τ_u τ_v : ℝ) (Λ : ℂ) :
    modeUpsilon f_u g_v D_u D_v τ_u τ_v Λ =
      modeEpsilon τ_u τ_v * (τ_u + τ_v) *
          (τ_u + τ_v - g_v * τ_u ^ 2 - f_u * τ_v ^ 2 -
            τ_u ^ 2 * D_v * Λ.re - τ_v ^ 2 * D_u * Λ.re) -
        Λ.im ^ 2 * (τ_u * D_v + τ_v * D_u) ^ 2 := rfl

/-- Scaled pivot `α = ε^2 * υ = rhA22`. -/
noncomputable def modeAlpha (f_u g_v D_u D_v τ_u τ_v : ℝ) (Λ : ℂ) : ℝ :=
  modeEpsilon τ_u τ_v ^ 2 * modeUpsilon f_u g_v D_u D_v τ_u τ_v Λ

theorem modeAlpha_def (f_u g_v D_u D_v τ_u τ_v : ℝ) (Λ : ℂ) :
    modeAlpha f_u g_v D_u D_v τ_u τ_v Λ =
      modeEpsilon τ_u τ_v ^ 2 * modeUpsilon f_u g_v D_u D_v τ_u τ_v Λ := rfl

/-- Generalized Routh-Hurwitz entry `β = a₁ (a₁ b₃ - b₄) + a₃ b₂ = rhB32`. -/
noncomputable def modeBeta (f_u g_v D_u D_v τ_u τ_v : ℝ) (Λ : ℂ) : ℝ :=
  let a₁ := coeffA1 τ_u τ_v
  let b₂ := coeffB2 D_u D_v τ_u τ_v Λ
  let a₃ := coeffA3 f_u g_v D_u D_v τ_u τ_v Λ
  let b₃ := coeffB3 D_u D_v τ_u τ_v Λ
  let b₄ := coeffB4 f_u g_v D_u D_v τ_u τ_v Λ
  a₁ * (a₁ * b₃ - b₄) + a₃ * b₂

theorem modeBeta_def (f_u g_v D_u D_v τ_u τ_v : ℝ) (Λ : ℂ) :
    modeBeta f_u g_v D_u D_v τ_u τ_v Λ =
      coeffA1 τ_u τ_v * (coeffA1 τ_u τ_v * coeffB3 D_u D_v τ_u τ_v Λ -
        coeffB4 f_u g_v D_u D_v τ_u τ_v Λ) +
      coeffA3 f_u g_v D_u D_v τ_u τ_v Λ * coeffB2 D_u D_v τ_u τ_v Λ := rfl

/-- Repaired second stability invariant `γ = rhA33`. -/
noncomputable def modeGamma (f_u f_v g_u g_v D_u D_v τ_u τ_v : ℝ) (Λ : ℂ) : ℝ :=
  let a₁ := coeffA1 τ_u τ_v
  let b₂ := coeffB2 D_u D_v τ_u τ_v Λ
  let a₃ := coeffA3 f_u g_v D_u D_v τ_u τ_v Λ
  let a₄ := coeffA4 f_u f_v g_u g_v D_u D_v τ_u τ_v Λ
  let b₄ := coeffB4 f_u g_v D_u D_v τ_u τ_v Λ
  let α := modeAlpha f_u g_v D_u D_v τ_u τ_v Λ
  let β := modeBeta f_u g_v D_u D_v τ_u τ_v Λ
  α * (a₃ * α - a₁ ^ 3 * a₄ + a₁ * b₂ * b₄) + (α * b₂ - a₁ * β) * β

theorem modeGamma_def (f_u f_v g_u g_v D_u D_v τ_u τ_v : ℝ) (Λ : ℂ) :
    modeGamma f_u f_v g_u g_v D_u D_v τ_u τ_v Λ =
      modeAlpha f_u g_v D_u D_v τ_u τ_v Λ *
          (coeffA3 f_u g_v D_u D_v τ_u τ_v Λ * modeAlpha f_u g_v D_u D_v τ_u τ_v Λ -
            coeffA1 τ_u τ_v ^ 3 * coeffA4 f_u f_v g_u g_v D_u D_v τ_u τ_v Λ +
            coeffA1 τ_u τ_v * coeffB2 D_u D_v τ_u τ_v Λ *
              coeffB4 f_u g_v D_u D_v τ_u τ_v Λ) +
        (modeAlpha f_u g_v D_u D_v τ_u τ_v Λ * coeffB2 D_u D_v τ_u τ_v Λ -
          coeffA1 τ_u τ_v * modeBeta f_u g_v D_u D_v τ_u τ_v Λ) *
          modeBeta f_u g_v D_u D_v τ_u τ_v Λ := rfl

/-- Generalized Routh-Hurwitz entry `η = rhB43`. -/
noncomputable def modeEta (f_u f_v g_u g_v D_u D_v τ_u τ_v : ℝ) (Λ : ℂ) : ℝ :=
  let a₁ := coeffA1 τ_u τ_v
  let b₂ := coeffB2 D_u D_v τ_u τ_v Λ
  let a₄ := coeffA4 f_u f_v g_u g_v D_u D_v τ_u τ_v Λ
  let b₄ := coeffB4 f_u g_v D_u D_v τ_u τ_v Λ
  let α := modeAlpha f_u g_v D_u D_v τ_u τ_v Λ
  let β := modeBeta f_u g_v D_u D_v τ_u τ_v Λ
  α ^ 2 * b₄ - (a₁ ^ 2 * a₄ - b₂ * b₄) * (α * b₂ - a₁ * β)

theorem modeEta_def (f_u f_v g_u g_v D_u D_v τ_u τ_v : ℝ) (Λ : ℂ) :
    modeEta f_u f_v g_u g_v D_u D_v τ_u τ_v Λ =
      modeAlpha f_u g_v D_u D_v τ_u τ_v Λ ^ 2 * coeffB4 f_u g_v D_u D_v τ_u τ_v Λ -
        (coeffA1 τ_u τ_v ^ 2 * coeffA4 f_u f_v g_u g_v D_u D_v τ_u τ_v Λ -
          coeffB2 D_u D_v τ_u τ_v Λ * coeffB4 f_u g_v D_u D_v τ_u τ_v Λ) *
          (modeAlpha f_u g_v D_u D_v τ_u τ_v Λ * coeffB2 D_u D_v τ_u τ_v Λ -
            coeffA1 τ_u τ_v * modeBeta f_u g_v D_u D_v τ_u τ_v Λ) := rfl

/-- Repaired third stability invariant `Δ = rhA44`. -/
noncomputable def modeDelta (f_u f_v g_u g_v D_u D_v τ_u τ_v : ℝ) (Λ : ℂ) : ℝ :=
  let a₁ := coeffA1 τ_u τ_v
  let b₂ := coeffB2 D_u D_v τ_u τ_v Λ
  let a₄ := coeffA4 f_u f_v g_u g_v D_u D_v τ_u τ_v Λ
  let b₄ := coeffB4 f_u g_v D_u D_v τ_u τ_v Λ
  let α := modeAlpha f_u g_v D_u D_v τ_u τ_v Λ
  let β := modeBeta f_u g_v D_u D_v τ_u τ_v Λ
  let γ := modeGamma f_u f_v g_u g_v D_u D_v τ_u τ_v Λ
  let η := modeEta f_u f_v g_u g_v D_u D_v τ_u τ_v Λ
  (γ * β - α * η) * η + (a₁ ^ 2 * a₄ - b₂ * b₄) * γ ^ 2

theorem modeDelta_def (f_u f_v g_u g_v D_u D_v τ_u τ_v : ℝ) (Λ : ℂ) :
    modeDelta f_u f_v g_u g_v D_u D_v τ_u τ_v Λ =
      (modeGamma f_u f_v g_u g_v D_u D_v τ_u τ_v Λ * modeBeta f_u g_v D_u D_v τ_u τ_v Λ -
          modeAlpha f_u g_v D_u D_v τ_u τ_v Λ * modeEta f_u f_v g_u g_v D_u D_v τ_u τ_v Λ) *
          modeEta f_u f_v g_u g_v D_u D_v τ_u τ_v Λ +
        (coeffA1 τ_u τ_v ^ 2 * coeffA4 f_u f_v g_u g_v D_u D_v τ_u τ_v Λ -
          coeffB2 D_u D_v τ_u τ_v Λ * coeffB4 f_u g_v D_u D_v τ_u τ_v Λ) *
          modeGamma f_u f_v g_u g_v D_u D_v τ_u τ_v Λ ^ 2 := rfl

/-- Identification of `modeMainPoly` with `Polynomial.complexQuartic`. -/
theorem modeMainPoly_eq_complexQuartic (f_u f_v g_u g_v D_u D_v τ_u τ_v : ℝ) (Λ : ℂ) :
    modeMainPoly f_u f_v g_u g_v D_u D_v τ_u τ_v Λ =
      Polynomial.complexQuartic
        (coeffA1 τ_u τ_v) coeffB1
        (coeffA2 f_u g_v D_u D_v τ_u τ_v Λ) (coeffB2 D_u D_v τ_u τ_v Λ)
        (coeffA3 f_u g_v D_u D_v τ_u τ_v Λ) (coeffB3 D_u D_v τ_u τ_v Λ)
        (coeffA4 f_u f_v g_u g_v D_u D_v τ_u τ_v Λ) (coeffB4 f_u g_v D_u D_v τ_u τ_v Λ) := rfl

/-- Algebraic identity equating `ε^2 * modeUpsilon` with `rhA22` when `τ_u ≠ 0` and `τ_v ≠ 0`. -/
theorem modeAlpha_eq_rhA22 (f_u f_v g_u g_v D_u D_v : ℝ) {τ_u τ_v : ℝ}
    (hτu : τ_u ≠ 0) (hτv : τ_v ≠ 0) (Λ : ℂ) :
    modeAlpha f_u g_v D_u D_v τ_u τ_v Λ =
      Polynomial.rhA22
        (coeffA1 τ_u τ_v) 0
        (coeffA2 f_u g_v D_u D_v τ_u τ_v Λ) (coeffB2 D_u D_v τ_u τ_v Λ)
        (coeffA3 f_u g_v D_u D_v τ_u τ_v Λ) (coeffB3 D_u D_v τ_u τ_v Λ)
        (coeffA4 f_u f_v g_u g_v D_u D_v τ_u τ_v Λ) (coeffB4 f_u g_v D_u D_v τ_u τ_v Λ) := by
  rw [Polynomial.rhA22_b1_zero, modeAlpha_def, modeUpsilon_def, modeEpsilon_def,
    coeffA1_def, coeffA2_def, coeffB2_def, coeffA3_def]
  field_simp [hτu, hτv]
  ring

/-- Algebraic identity equating `modeBeta` with `rhB32`. -/
theorem modeBeta_eq_rhB32 (f_u f_v g_u g_v D_u D_v τ_u τ_v : ℝ) (Λ : ℂ) :
    modeBeta f_u g_v D_u D_v τ_u τ_v Λ =
      Polynomial.rhB32
        (coeffA1 τ_u τ_v) 0
        (coeffA2 f_u g_v D_u D_v τ_u τ_v Λ) (coeffB2 D_u D_v τ_u τ_v Λ)
        (coeffA3 f_u g_v D_u D_v τ_u τ_v Λ) (coeffB3 D_u D_v τ_u τ_v Λ)
        (coeffA4 f_u f_v g_u g_v D_u D_v τ_u τ_v Λ) (coeffB4 f_u g_v D_u D_v τ_u τ_v Λ) := by
  rw [Polynomial.rhB32_b1_zero, modeBeta_def]

/-- Algebraic identity equating `modeGamma` with `rhA33` when `τ_u ≠ 0` and `τ_v ≠ 0`. -/
theorem modeGamma_eq_rhA33 (f_u f_v g_u g_v D_u D_v : ℝ) {τ_u τ_v : ℝ}
    (hτu : τ_u ≠ 0) (hτv : τ_v ≠ 0) (Λ : ℂ) :
    modeGamma f_u f_v g_u g_v D_u D_v τ_u τ_v Λ =
      Polynomial.rhA33
        (coeffA1 τ_u τ_v) 0
        (coeffA2 f_u g_v D_u D_v τ_u τ_v Λ) (coeffB2 D_u D_v τ_u τ_v Λ)
        (coeffA3 f_u g_v D_u D_v τ_u τ_v Λ) (coeffB3 D_u D_v τ_u τ_v Λ)
        (coeffA4 f_u f_v g_u g_v D_u D_v τ_u τ_v Λ) (coeffB4 f_u g_v D_u D_v τ_u τ_v Λ) := by
  rw [Polynomial.rhA33_b1_zero, modeGamma_def,
    modeAlpha_eq_rhA22 f_u f_v g_u g_v D_u D_v hτu hτv,
    modeBeta_eq_rhB32 f_u f_v g_u g_v D_u D_v]

/-- Algebraic identity equating `modeEta` with `rhB43` when `τ_u ≠ 0` and `τ_v ≠ 0`. -/
theorem modeEta_eq_rhB43 (f_u f_v g_u g_v D_u D_v : ℝ) {τ_u τ_v : ℝ}
    (hτu : τ_u ≠ 0) (hτv : τ_v ≠ 0) (Λ : ℂ) :
    modeEta f_u f_v g_u g_v D_u D_v τ_u τ_v Λ =
      Polynomial.rhB43
        (coeffA1 τ_u τ_v) 0
        (coeffA2 f_u g_v D_u D_v τ_u τ_v Λ) (coeffB2 D_u D_v τ_u τ_v Λ)
        (coeffA3 f_u g_v D_u D_v τ_u τ_v Λ) (coeffB3 D_u D_v τ_u τ_v Λ)
        (coeffA4 f_u f_v g_u g_v D_u D_v τ_u τ_v Λ) (coeffB4 f_u g_v D_u D_v τ_u τ_v Λ) := by
  rw [Polynomial.rhB43_b1_zero, modeEta_def,
    modeAlpha_eq_rhA22 f_u f_v g_u g_v D_u D_v hτu hτv,
    modeBeta_eq_rhB32 f_u f_v g_u g_v D_u D_v]

/-- Algebraic identity equating `modeDelta` with `rhA44` when `τ_u ≠ 0` and `τ_v ≠ 0`. -/
theorem modeDelta_eq_rhA44 (f_u f_v g_u g_v D_u D_v : ℝ) {τ_u τ_v : ℝ}
    (hτu : τ_u ≠ 0) (hτv : τ_v ≠ 0) (Λ : ℂ) :
    modeDelta f_u f_v g_u g_v D_u D_v τ_u τ_v Λ =
      Polynomial.rhA44
        (coeffA1 τ_u τ_v) 0
        (coeffA2 f_u g_v D_u D_v τ_u τ_v Λ) (coeffB2 D_u D_v τ_u τ_v Λ)
        (coeffA3 f_u g_v D_u D_v τ_u τ_v Λ) (coeffB3 D_u D_v τ_u τ_v Λ)
        (coeffA4 f_u f_v g_u g_v D_u D_v τ_u τ_v Λ) (coeffB4 f_u g_v D_u D_v τ_u τ_v Λ) := by
  rw [Polynomial.rhA44_b1_zero, modeDelta_def,
    modeAlpha_eq_rhA22 f_u f_v g_u g_v D_u D_v hτu hτv,
    modeBeta_eq_rhB32 f_u f_v g_u g_v D_u D_v,
    modeGamma_eq_rhA33 f_u f_v g_u g_v D_u D_v hτu hτv,
    modeEta_eq_rhB43 f_u f_v g_u g_v D_u D_v hτu hτv]

/-- **Generalized Routh-Hurwitz Criterion for Hyperbolic Reaction-Diffusion Modes**:
when `0 < τ_u` and `0 < τ_v`, `modeMainPoly ... Λ` is complex Hurwitz stable if and only if
`modeUpsilon > 0`, `modeGamma > 0`, and `modeDelta > 0`. -/
theorem isComplexHurwitz_modeMainPoly_iff (f_u f_v g_u g_v D_u D_v : ℝ)
    {τ_u τ_v : ℝ} (hτu : 0 < τ_u) (hτv : 0 < τ_v) (Λ : ℂ) :
    (modeMainPoly f_u f_v g_u g_v D_u D_v τ_u τ_v Λ).IsComplexHurwitz ↔
      0 < modeUpsilon f_u g_v D_u D_v τ_u τ_v Λ ∧
      0 < modeGamma f_u f_v g_u g_v D_u D_v τ_u τ_v Λ ∧
      0 < modeDelta f_u f_v g_u g_v D_u D_v τ_u τ_v Λ := by
  rw [modeMainPoly_eq_complexQuartic, coeffB1_def, Polynomial.isComplexHurwitz_complexQuartic_iff,
    Polynomial.rhA11_def,
    ← modeAlpha_eq_rhA22 f_u f_v g_u g_v D_u D_v hτu.ne' hτv.ne',
    ← modeGamma_eq_rhA33 f_u f_v g_u g_v D_u D_v hτu.ne' hτv.ne',
    ← modeDelta_eq_rhA44 f_u f_v g_u g_v D_u D_v hτu.ne' hτv.ne']
  have ha1 : 0 < coeffA1 τ_u τ_v := by
    rw [coeffA1_def]
    positivity
  have hε2 : 0 < modeEpsilon τ_u τ_v ^ 2 := by
    rw [modeEpsilon_def]
    positivity
  simp only [ha1, true_and, modeAlpha_def, mul_pos_iff_of_pos_left hε2]

/-- **End-to-End Linear Stability Criterion for Directed Hyperbolic Reaction-Diffusion Networks**:
for `0 < τ_u` and `0 < τ_v`, the full `4|V| × 4|V|` linearization matrix
`hyperbolicRDLinearization` is Hurwitz stable if and only if every complex eigenvalue `Λ` of
`networkLaplacian A` satisfies the three generalized Routh-Hurwitz inequalities
`modeUpsilon > 0`, `modeGamma > 0`, and `modeDelta > 0`. -/
theorem isHurwitzStable_hyperbolicRDLinearization_routhHurwitz_iff {V : Type*} [Fintype V]
    [DecidableEq V] (f_u f_v g_u g_v D_u D_v : ℝ) {τ_u τ_v : ℝ} (hτu : 0 < τ_u)
    (hτv : 0 < τ_v) (A : Matrix V V ℝ) :
    (hyperbolicRDLinearization f_u f_v g_u g_v D_u D_v τ_u τ_v A).IsHurwitzStable ↔
      ∀ Λ : ℂ, Polynomial.aeval Λ (networkLaplacian A).charpoly = 0 →
        0 < modeUpsilon f_u g_v D_u D_v τ_u τ_v Λ ∧
        0 < modeGamma f_u f_v g_u g_v D_u D_v τ_u τ_v Λ ∧
        0 < modeDelta f_u f_v g_u g_v D_u D_v τ_u τ_v Λ := by
  rw [isHurwitzStable_hyperbolicRDLinearization_iff f_u f_v g_u g_v D_u D_v hτu.ne' hτv.ne' A]
  refine forall₂_congr fun Λ _ ↦ ?_
  exact isComplexHurwitz_modeMainPoly_iff f_u f_v g_u g_v D_u D_v hτu hτv Λ

/-- **Nonlinear Local Exponential Stability via the Generalized Routh-Hurwitz Criterion**: if
`(u*, v*)` is a homogeneous equilibrium where `f` and `g` are Fréchet differentiable, `0 < τ_u`,
`0 < τ_v`, and every eigenvalue `Λ` of `networkLaplacian A` satisfies `modeUpsilon > 0`,
`modeGamma > 0`, and `modeDelta > 0`, then every trajectory of `hyperbolicRDVectorField` starting
sufficiently close to `homogEq u* v*` remains in the `r`-ball and decays exponentially. -/
theorem exists_ball_localExpDecay_hyperbolicRD_routhHurwitz {V : Type*} [Fintype V]
    [DecidableEq V] {f g : ℝ → ℝ → ℝ} {uStar vStar f_u f_v g_u g_v D_u D_v τ_u τ_v r : ℝ}
    {A : Matrix V V ℝ} (hr : 0 < r) (hf0 : f uStar vStar = 0) (hg0 : g uStar vStar = 0)
    (hfderiv : HasFDerivAt (fun p : ℝ × ℝ ↦ f p.1 p.2)
      (f_u • ContinuousLinearMap.fst ℝ ℝ ℝ + f_v • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (uStar, vStar))
    (hgderiv : HasFDerivAt (fun p : ℝ × ℝ ↦ g p.1 p.2)
      (g_u • ContinuousLinearMap.fst ℝ ℝ ℝ + g_v • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (uStar, vStar))
    (hτu : 0 < τ_u) (hτv : 0 < τ_v)
    (hmodes : ∀ Λ : ℂ, Polynomial.aeval Λ (networkLaplacian A).charpoly = 0 →
      0 < modeUpsilon f_u g_v D_u D_v τ_u τ_v Λ ∧
      0 < modeGamma f_u f_v g_u g_v D_u D_v τ_u τ_v Λ ∧
      0 < modeDelta f_u f_v g_u g_v D_u D_v τ_u τ_v Λ) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → (V ⊕ V) ⊕ (V ⊕ V) → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x
            (hyperbolicRDVectorField f g D_u D_v τ_u τ_v A (x t)) (Set.Ici 0) t) →
        ‖x 0 - homogEq uStar vStar‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - homogEq uStar vStar‖ < r ∧
          ‖x t - homogEq uStar vStar‖ ≤ K * Real.exp (-α * t) * ‖x 0 - homogEq uStar vStar‖ :=
  exists_ball_localExpDecay_hyperbolicRD hr hf0 hg0 hfderiv hgderiv hτu.ne' hτv.ne'
    fun Λ hΛ ↦ (isComplexHurwitz_modeMainPoly_iff f_u f_v g_u g_v D_u D_v hτu hτv Λ).mpr
      (hmodes Λ hΛ)

end GeneralizedRouthHurwitzMode

/-! ### 2. Section 4 Brusselator Model and Directed 4-Cycle Benchmark Witnesses -/

section BrusselatorAndWitnesses

/-- Activator kinetics `f(u, v) = 1 - (b + 1) u + c u^2 v` of the two-parameter Brusselator
model (`b, c > 0`), whose unique equilibrium `(1, b / c)` has reaction Jacobian
`[[b - 1, c], [-b, -c]]`. -/
def brusselatorF (b c u v : ℝ) : ℝ := 1 - (b + 1) * u + c * u ^ 2 * v

/-- Inhibitor kinetics `g(u, v) = b u - c u^2 v` of the two-parameter Brusselator model. -/
def brusselatorG (b c u v : ℝ) : ℝ := b * u - c * u ^ 2 * v

theorem brusselatorF_def (b c u v : ℝ) :
    brusselatorF b c u v = 1 - (b + 1) * u + c * u ^ 2 * v := rfl

theorem brusselatorG_def (b c u v : ℝ) :
    brusselatorG b c u v = b * u - c * u ^ 2 * v := rfl

/-- Homogeneous equilibrium coordinate `u* = 1`. -/
def brusselatorEqU : ℝ := 1

/-- Homogeneous equilibrium coordinate `v* = b / c`. -/
noncomputable def brusselatorEqV (b c : ℝ) : ℝ := b / c

theorem brusselatorEqU_def : brusselatorEqU = 1 := rfl

theorem brusselatorEqV_def (b c : ℝ) : brusselatorEqV b c = b / c := rfl

/-- The Brusselator activator reaction vanishes at `(1, b / c)` for `c ≠ 0`. -/
theorem brusselatorF_eq_zero (b : ℝ) {c : ℝ} (hc : c ≠ 0) :
    brusselatorF b c brusselatorEqU (brusselatorEqV b c) = 0 := by
  rw [brusselatorF_def, brusselatorEqU, brusselatorEqV]
  field_simp [hc]
  ring

/-- The Brusselator inhibitor reaction vanishes at `(1, b / c)` for `c ≠ 0`. -/
theorem brusselatorG_eq_zero (b : ℝ) {c : ℝ} (hc : c ≠ 0) :
    brusselatorG b c brusselatorEqU (brusselatorEqV b c) = 0 := by
  rw [brusselatorG_def, brusselatorEqU, brusselatorEqV]
  field_simp [hc]
  ring

/-- Uniqueness of the Brusselator homogeneous equilibrium `(1, b / c)` for `c ≠ 0`. -/
theorem brusselator_eq_zero_iff (b : ℝ) {c : ℝ} (hc : c ≠ 0) (u v : ℝ) :
    brusselatorF b c u v = 0 ∧ brusselatorG b c u v = 0 ↔
      u = brusselatorEqU ∧ v = brusselatorEqV b c := by
  constructor
  · rintro ⟨hf, hg⟩
    rw [brusselatorF_def] at hf
    rw [brusselatorG_def] at hg
    have hu : u = brusselatorEqU := by
      rw [brusselatorEqU_def]
      linear_combination -hf - hg
    refine ⟨hu, ?_⟩
    rw [hu, brusselatorEqU_def] at hg
    rw [brusselatorEqV_def, eq_div_iff hc]
    linear_combination -hg
  · rintro ⟨rfl, rfl⟩
    exact ⟨brusselatorF_eq_zero b hc, brusselatorG_eq_zero b hc⟩

/-- Fréchet derivative of `brusselatorF` at `(1, b / c)` is `(b - 1, c)`. -/
theorem hasFDerivAt_brusselatorF (b : ℝ) {c : ℝ} (hc : c ≠ 0) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ brusselatorF b c p.1 p.2)
      ((b - 1) • ContinuousLinearMap.fst ℝ ℝ ℝ + c • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (brusselatorEqU, brusselatorEqV b c) := by
  have hu : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ)
      (brusselatorEqU, brusselatorEqV b c) := hasFDerivAt_fst
  have hv : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ)
      (brusselatorEqU, brusselatorEqV b c) := hasFDerivAt_snd
  have hfn : (fun p : ℝ × ℝ ↦ brusselatorF b c p.1 p.2) =
      fun p : ℝ × ℝ ↦ (1 : ℝ) - (b + 1) * p.1 + c * ((p.1 * p.1) * p.2) := by
    ext p
    rw [brusselatorF_def]
    ring
  rw [hfn]
  have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ (1 : ℝ) - (b + 1) * p.1)
      ((-(b + 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ)
      (brusselatorEqU, brusselatorEqV b c) := by
    convert (hasFDerivAt_const (1 : ℝ) (brusselatorEqU, brusselatorEqV b c)).sub
      (hu.const_mul (b + 1)) using 1
    refine ContinuousLinearMap.ext fun p ↦ ?_
    simp
    ring
  have h2 := ((hu.mul hu).mul hv).const_mul c
  convert h1.add h2 using 1
  refine ContinuousLinearMap.ext fun p ↦ ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, Pi.mul_apply, brusselatorEqU, brusselatorEqV]
  field_simp [hc]
  ring

/-- Fréchet derivative of `brusselatorG` at `(1, b / c)` is `(-b, -c)`. -/
theorem hasFDerivAt_brusselatorG (b : ℝ) {c : ℝ} (hc : c ≠ 0) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ brusselatorG b c p.1 p.2)
      ((-b) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-c) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (brusselatorEqU, brusselatorEqV b c) := by
  have hu : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ)
      (brusselatorEqU, brusselatorEqV b c) := hasFDerivAt_fst
  have hv : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ)
      (brusselatorEqU, brusselatorEqV b c) := hasFDerivAt_snd
  have hfn : (fun p : ℝ × ℝ ↦ brusselatorG b c p.1 p.2) =
      fun p : ℝ × ℝ ↦ b * p.1 - c * ((p.1 * p.1) * p.2) := by
    ext p
    rw [brusselatorG_def]
    ring
  rw [hfn]
  have h1 := hu.const_mul b
  have h2 := ((hu.mul hu).mul hv).const_mul c
  convert h1.sub h2 using 1
  refine ContinuousLinearMap.ext fun p ↦ ?_
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, Pi.mul_apply, brusselatorEqU, brusselatorEqV]
  field_simp [hc]
  ring

/-- Hurwitz stability of the isolated Brusselator Jacobian `J₀ = [[b - 1, c], [-b, -c]]`:
for `c > 0`, `J₀` is Hurwitz stable if and only if `b < c + 1`. -/
theorem brusselatorIsolatedJacobian_isHurwitzStable_iff (b : ℝ) {c : ℝ} (hc : 0 < c) :
    (isolatedJacobian (b - 1) c (-b) (-c)).IsHurwitzStable ↔ b < c + 1 := by
  rw [isolatedJacobian_isHurwitzStable_iff]
  have hdet : 0 < (b - 1) * (-c) - c * (-b) := by
    linarith [show (b - 1) * (-c) - c * (-b) = c by ring]
  simp only [hdet, and_true]
  constructor <;> intro h <;> linarith

/-- Adjacency matrix of the directed 4-cycle `0 ← 3 ← 2 ← 1 ← 0` (incoming convention
`A i j = 1` iff `j → i`, i.e., `i = (j + 1) mod 4`). -/
def directedCycle4Matrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j : Fin 4 ↦ if i = j + 1 then 1 else 0

theorem directedCycle4Matrix_def :
    directedCycle4Matrix = Matrix.of fun i j : Fin 4 ↦ if i = j + 1 then 1 else 0 := rfl

@[simp, grind =]
theorem directedCycle4Matrix_apply (i j : Fin 4) :
    directedCycle4Matrix i j = if i = j + 1 then 1 else 0 := rfl

/-- Symmetrized undirected 4-cycle adjacency matrix `A_sym = (A + Aᵀ) / 2`. -/
noncomputable def undirectedCycle4Matrix : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 2 : ℝ) • (directedCycle4Matrix + directedCycle4Matrixᵀ)

theorem undirectedCycle4Matrix_def :
    undirectedCycle4Matrix = (1 / 2 : ℝ) • (directedCycle4Matrix + directedCycle4Matrixᵀ) := rfl

@[simp, grind =]
theorem undirectedCycle4Matrix_apply (i j : Fin 4) :
    undirectedCycle4Matrix i j =
      (1 / 2 : ℝ) * (directedCycle4Matrix i j + directedCycle4Matrix j i) := rfl

private noncomputable def dirC4Char : Fin 4 → Fin 4 → ℝ[X]
  | 0, 0 => X + 1 | 1, 1 => X + 1 | 2, 2 => X + 1 | 3, 3 => X + 1
  | 1, 0 => -1    | 2, 1 => -1    | 3, 2 => -1    | 0, 3 => -1
  | _, _ => 0

private lemma outWeight_directedCycle4Matrix (i : Fin 4) :
    directedCycle4Matrix.outWeight i = 1 := by
  rw [Matrix.outWeight_def, Fin.sum_univ_four]
  fin_cases i <;> simp [directedCycle4Matrix_apply]

private lemma charmatrix_directedCycle4 (i j : Fin 4) :
    (networkLaplacian directedCycle4Matrix).charmatrix i j = dirC4Char i j := by
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.charmatrix, networkLaplacian_apply, outWeight_directedCycle4Matrix,
      directedCycle4Matrix_apply, dirC4Char]

private lemma charpoly_directedCycle4_eq :
    (networkLaplacian directedCycle4Matrix).charpoly = (X + 1) ^ 4 - 1 := by
  rw [Matrix.charpoly, Matrix.det_fin_four]
  simp only [charmatrix_directedCycle4, Fin.isValue, dirC4Char]
  ring

private noncomputable def undirC4Char : Fin 4 → Fin 4 → ℝ[X]
  | 0, 0 => X + 1 | 1, 1 => X + 1 | 2, 2 => X + 1 | 3, 3 => X + 1
  | 0, 1 => -C (1 / 2 : ℝ) | 0, 3 => -C (1 / 2 : ℝ)
  | 1, 0 => -C (1 / 2 : ℝ) | 1, 2 => -C (1 / 2 : ℝ)
  | 2, 1 => -C (1 / 2 : ℝ) | 2, 3 => -C (1 / 2 : ℝ)
  | 3, 0 => -C (1 / 2 : ℝ) | 3, 2 => -C (1 / 2 : ℝ)
  | _, _ => 0

private lemma outWeight_undirectedCycle4Matrix (i : Fin 4) :
    undirectedCycle4Matrix.outWeight i = 1 := by
  rw [Matrix.outWeight_def, Fin.sum_univ_four]
  fin_cases i <;> simp [undirectedCycle4Matrix_apply, directedCycle4Matrix_apply] <;> norm_num

private lemma charmatrix_undirectedCycle4 (i j : Fin 4) :
    (networkLaplacian undirectedCycle4Matrix).charmatrix i j = undirC4Char i j := by
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.charmatrix, networkLaplacian_apply, outWeight_undirectedCycle4Matrix,
      undirectedCycle4Matrix_apply, directedCycle4Matrix_apply, undirC4Char]

private lemma charpoly_undirectedCycle4_eq :
    (networkLaplacian undirectedCycle4Matrix).charpoly = X * (X + 1) ^ 2 * (X + 2) := by
  rw [Matrix.charpoly, Matrix.det_fin_four]
  simp only [charmatrix_undirectedCycle4, Fin.isValue, undirC4Char]
  refine Polynomial.funext fun x ↦ ?_
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_neg, eval_X, eval_C, eval_one,
    eval_ofNat, eval_zero]
  ring

/-- Exact complex spectrum `{0, -2, -1 + i, -1 - i}` of `networkLaplacian directedCycle4Matrix`.
-/
theorem aeval_charpoly_directedCycle4_iff (Λ : ℂ) :
    Polynomial.aeval Λ (networkLaplacian directedCycle4Matrix).charpoly = 0 ↔
      Λ = 0 ∨ Λ = -2 ∨ Λ = -1 + Complex.I ∨ Λ = -1 - Complex.I := by
  rw [charpoly_directedCycle4_eq, map_sub, map_pow, map_add, Polynomial.aeval_X, map_one]
  have hfac : (Λ + 1) ^ 4 - 1 =
      Λ * (Λ + 2) * (Λ + 1 - Complex.I) * (Λ + 1 + Complex.I) := by
    calc (Λ + 1) ^ 4 - 1
        = ((Λ + 1) ^ 2 - 1) * ((Λ + 1) ^ 2 + 1) := by ring
      _ = (Λ * (Λ + 2)) * ((Λ + 1) ^ 2 - Complex.I ^ 2) := by
        rw [Complex.I_sq]; ring
      _ = Λ * (Λ + 2) * (Λ + 1 - Complex.I) * (Λ + 1 + Complex.I) := by ring
  rw [hfac, mul_eq_zero, mul_eq_zero, mul_eq_zero]
  constructor
  · rintro (((h0 | h2) | hm) | hp)
    · exact Or.inl h0
    · exact Or.inr (Or.inl (by linear_combination h2))
    · exact Or.inr (Or.inr (Or.inl (by linear_combination hm)))
    · exact Or.inr (Or.inr (Or.inr (by linear_combination hp)))
  · rintro (rfl | rfl | rfl | rfl)
    · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inl (Or.inr (by ring)))
    · exact Or.inl (Or.inr (by ring))
    · exact Or.inr (by ring)

/-- Exact spectrum `{0, -1, -2}` of the symmetrized undirected 4-cycle Laplacian
`networkLaplacian undirectedCycle4Matrix`. -/
theorem aeval_charpoly_undirectedCycle4_iff (Λ : ℂ) :
    Polynomial.aeval Λ (networkLaplacian undirectedCycle4Matrix).charpoly = 0 ↔
      Λ = 0 ∨ Λ = -1 ∨ Λ = -2 := by
  rw [charpoly_undirectedCycle4_eq, map_mul, map_mul, map_pow, map_add, map_add,
    Polynomial.aeval_X, map_one, map_ofNat]
  simp only [mul_eq_zero, sq_eq_zero_iff]
  constructor
  · rintro ((h0 | h1) | h2)
    · exact Or.inl h0
    · exact Or.inr (Or.inl (by linear_combination h1))
    · exact Or.inr (Or.inr (by linear_combination h2))
  · rintro (rfl | rfl | rfl)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (by ring))
    · exact Or.inr (by ring)

/-- **Brusselator Directed 4-Cycle Benchmark Witness**:
for the Brusselator with `(b, c) = (1, 3)`, `(u*, v*) = (1, 1/3)`, and `(D_u, D_v) = (1, 1)`:
1. The isolated equilibrium is Hurwitz stable (`J₀` has `trace = -3 < 0`, `det = 3 > 0`).
2. At inertia `τ_u = τ_v = 1/2`, the directed 4-cycle hyperbolic Brusselator system is
   globally Hurwitz stable (`isHurwitzStable_hyperbolicRDLinearization_routhHurwitz_iff`) and
   nonlinearly locally exponentially stable (`exists_ball_localExpDecay_hyperbolicRD_routhHurwitz`).
3. Increasing inertia to `τ_u = τ_v = 1` preserves Hurwitz stability on the symmetrized
   undirected 4-cycle `undirectedCycle4Matrix`, while the complex Laplacian eigenvalues `-1 ± i` of
   `directedCycle4Matrix` violate `modeDelta > 0`, destabilizing the directed network. -/
theorem directedCycle4_brusselator_stabilization_and_destabilization_witness :
    (isolatedJacobian (0 : ℝ) 3 (-1) (-3)).IsHurwitzStable ∧
    (hyperbolicRDLinearization (0 : ℝ) 3 (-1) (-3) 1 1 (1 / 2) (1 / 2)
      directedCycle4Matrix).IsHurwitzStable ∧
    (∀ r > (0 : ℝ), ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → ((Fin 4 ⊕ Fin 4) ⊕ (Fin 4 ⊕ Fin 4)) → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x
            (hyperbolicRDVectorField (brusselatorF 1 3) (brusselatorG 1 3)
              1 1 (1 / 2) (1 / 2) directedCycle4Matrix (x t))
            (Set.Ici 0) t) →
        ‖x 0 - homogEq (brusselatorEqU) (brusselatorEqV 1 3)‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - homogEq (brusselatorEqU) (brusselatorEqV 1 3)‖ < r ∧
          ‖x t - homogEq (brusselatorEqU) (brusselatorEqV 1 3)‖ ≤
            K * Real.exp (-α * t) * ‖x 0 - homogEq (brusselatorEqU) (brusselatorEqV 1 3)‖) ∧
    (hyperbolicRDLinearization (0 : ℝ) 3 (-1) (-3) 1 1 1 1
      undirectedCycle4Matrix).IsHurwitzStable ∧
    ¬ (hyperbolicRDLinearization (0 : ℝ) 3 (-1) (-3) 1 1 1 1
      directedCycle4Matrix).IsHurwitzStable := by
  have hiso : (isolatedJacobian (0 : ℝ) 3 (-1) (-3)).IsHurwitzStable := by
    have h := brusselatorIsolatedJacobian_isHurwitzStable_iff (1 : ℝ) (by norm_num : (0 : ℝ) < 3)
    simpa [show (1 : ℝ) - 1 = 0 by norm_num] using h.mpr (by norm_num)
  have hmodes1 : ∀ Λ : ℂ, Polynomial.aeval Λ (networkLaplacian directedCycle4Matrix).charpoly = 0 →
      0 < modeUpsilon 0 (-3) 1 1 (1 / 2) (1 / 2) Λ ∧
      0 < modeGamma 0 3 (-1) (-3) 1 1 (1 / 2) (1 / 2) Λ ∧
      0 < modeDelta 0 3 (-1) (-3) 1 1 (1 / 2) (1 / 2) Λ := by
    intro Λ hΛ
    rw [aeval_charpoly_directedCycle4_iff] at hΛ
    rcases hΛ with rfl | rfl | rfl | rfl
    · simp only [modeUpsilon_def, modeGamma_def, modeDelta_def, modeAlpha_def, modeBeta_def,
        modeEta_def, modeEpsilon_def, coeffA1_def, coeffB2_def, coeffA3_def, coeffB3_def,
        coeffA4_def, coeffB4_def, Complex.zero_re, Complex.zero_im]
      norm_num
    · simp only [modeUpsilon_def, modeGamma_def, modeDelta_def, modeAlpha_def, modeBeta_def,
        modeEta_def, modeEpsilon_def, coeffA1_def, coeffB2_def, coeffA3_def, coeffB3_def,
        coeffA4_def, coeffB4_def, Complex.neg_re, Complex.neg_im]
      norm_num
    · simp only [modeUpsilon_def, modeGamma_def, modeDelta_def, modeAlpha_def, modeBeta_def,
        modeEta_def, modeEpsilon_def, coeffA1_def, coeffB2_def, coeffA3_def, coeffB3_def,
        coeffA4_def, coeffB4_def, Complex.add_re, Complex.neg_re, Complex.one_re, Complex.I_re,
        Complex.add_im, Complex.neg_im, Complex.one_im, Complex.I_im]
      norm_num
    · simp only [modeUpsilon_def, modeGamma_def, modeDelta_def, modeAlpha_def, modeBeta_def,
        modeEta_def, modeEpsilon_def, coeffA1_def, coeffB2_def, coeffA3_def, coeffB3_def,
        coeffA4_def, coeffB4_def, Complex.sub_re, Complex.neg_re, Complex.one_re, Complex.I_re,
        Complex.sub_im, Complex.neg_im, Complex.one_im, Complex.I_im]
      norm_num
  have hlin1 : (hyperbolicRDLinearization (0 : ℝ) 3 (-1) (-3) 1 1 (1 / 2) (1 / 2)
      directedCycle4Matrix).IsHurwitzStable :=
    (isHurwitzStable_hyperbolicRDLinearization_routhHurwitz_iff 0 3 (-1) (-3) 1 1
      (by norm_num) (by norm_num) directedCycle4Matrix).mpr hmodes1
  have hnl1 : ∀ r > (0 : ℝ), ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → ((Fin 4 ⊕ Fin 4) ⊕ (Fin 4 ⊕ Fin 4)) → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x
            (hyperbolicRDVectorField (brusselatorF 1 3) (brusselatorG 1 3)
              1 1 (1 / 2) (1 / 2) directedCycle4Matrix (x t))
            (Set.Ici 0) t) →
        ‖x 0 - homogEq (brusselatorEqU) (brusselatorEqV 1 3)‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - homogEq (brusselatorEqU) (brusselatorEqV 1 3)‖ < r ∧
          ‖x t - homogEq (brusselatorEqU) (brusselatorEqV 1 3)‖ ≤
            K * Real.exp (-α * t) * ‖x 0 - homogEq (brusselatorEqU) (brusselatorEqV 1 3)‖ := by
    intro r hr
    have hf0 := brusselatorF_eq_zero (1 : ℝ) (by norm_num : (3 : ℝ) ≠ 0)
    have hg0 := brusselatorG_eq_zero (1 : ℝ) (by norm_num : (3 : ℝ) ≠ 0)
    have hfd : HasFDerivAt (fun p : ℝ × ℝ ↦ brusselatorF 1 3 p.1 p.2)
        ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (3 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (brusselatorEqU, brusselatorEqV 1 3) := by
      simpa [sub_self] using hasFDerivAt_brusselatorF (1 : ℝ) (by norm_num : (3 : ℝ) ≠ 0)
    have hgd := hasFDerivAt_brusselatorG (1 : ℝ) (by norm_num : (3 : ℝ) ≠ 0)
    exact exists_ball_localExpDecay_hyperbolicRD_routhHurwitz hr hf0 hg0 hfd hgd
      (by norm_num) (by norm_num) hmodes1
  have hsym2 : (hyperbolicRDLinearization (0 : ℝ) 3 (-1) (-3) 1 1 1 1
      undirectedCycle4Matrix).IsHurwitzStable := by
    rw [isHurwitzStable_hyperbolicRDLinearization_routhHurwitz_iff 0 3 (-1) (-3) 1 1
      (by norm_num) (by norm_num) undirectedCycle4Matrix]
    intro Λ hΛ
    rw [aeval_charpoly_undirectedCycle4_iff] at hΛ
    rcases hΛ with rfl | rfl | rfl
    · simp only [modeUpsilon_def, modeGamma_def, modeDelta_def, modeAlpha_def, modeBeta_def,
        modeEta_def, modeEpsilon_def, coeffA1_def, coeffB2_def, coeffA3_def, coeffB3_def,
        coeffA4_def, coeffB4_def, Complex.zero_re, Complex.zero_im]
      norm_num
    · simp only [modeUpsilon_def, modeGamma_def, modeDelta_def, modeAlpha_def, modeBeta_def,
        modeEta_def, modeEpsilon_def, coeffA1_def, coeffB2_def, coeffA3_def, coeffB3_def,
        coeffA4_def, coeffB4_def, Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im]
      norm_num
    · simp only [modeUpsilon_def, modeGamma_def, modeDelta_def, modeAlpha_def, modeBeta_def,
        modeEta_def, modeEpsilon_def, coeffA1_def, coeffB2_def, coeffA3_def, coeffB3_def,
        coeffA4_def, coeffB4_def, Complex.neg_re, Complex.neg_im]
      norm_num
  have hdir2_not : ¬ (hyperbolicRDLinearization (0 : ℝ) 3 (-1) (-3) 1 1 1 1
      directedCycle4Matrix).IsHurwitzStable := by
    rw [isHurwitzStable_hyperbolicRDLinearization_routhHurwitz_iff 0 3 (-1) (-3) 1 1
      (by norm_num) (by norm_num) directedCycle4Matrix]
    intro h
    have hspec : Polynomial.aeval (-1 + Complex.I)
        (networkLaplacian directedCycle4Matrix).charpoly = 0 :=
      (aeval_charpoly_directedCycle4_iff (-1 + Complex.I)).mpr (Or.inr (Or.inr (Or.inl rfl)))
    have hdel := (h (-1 + Complex.I) hspec).2.2
    simp only [modeDelta_def, modeGamma_def, modeAlpha_def, modeUpsilon_def, modeBeta_def,
      modeEta_def, modeEpsilon_def, coeffA1_def, coeffB2_def, coeffA3_def, coeffB3_def,
      coeffA4_def, coeffB4_def, Complex.add_re, Complex.neg_re, Complex.one_re, Complex.I_re,
      Complex.add_im, Complex.neg_im, Complex.one_im, Complex.I_im] at hdel
    norm_num at hdel
  exact ⟨hiso, hlin1, hnl1, hsym2, hdir2_not⟩

/-- Directed 3-blowup of the 4-cycle on `Fin 4 × Fin 3` (`(a, _) → (a + 1, _)`), a loopless,
non-symmetric simple digraph of uniform in-degree `3` whose complex in-Laplacian eigenvalue
`-3 + 3i` triggers inertia-driven instability at the Brusselator configuration `(1.3, 14, 0.5,
0.5, 2, 1)`. -/
def directedCycle4Blowup3Digraph : Digraph (Fin 4 × Fin 3) where
  Adj u v := u.1 + 1 = v.1

theorem directedCycle4Blowup3Digraph_def :
    directedCycle4Blowup3Digraph = ⟨fun u v : Fin 4 × Fin 3 ↦ u.1 + 1 = v.1⟩ := rfl

@[simp, grind =]
theorem directedCycle4Blowup3Digraph_adj (u v : Fin 4 × Fin 3) :
    directedCycle4Blowup3Digraph.Adj u v ↔ u.1 + 1 = v.1 := Iff.rfl

/-- `directedCycle4Blowup3Digraph` is loopless. -/
theorem isLoopless_directedCycle4Blowup3Digraph : directedCycle4Blowup3Digraph.IsLoopless := by
  intro u hu
  rw [directedCycle4Blowup3Digraph_adj] at hu
  revert u
  decide

/-- **Universal Symmetric Stability for the Brusselator Parameter Set `(1.3, 14, 0.5, 0.5, 2, 1)`**:
for every finite network vertex set `V` and every symmetric nonnegative weight matrix `A` (in
particular, every symmetrized adjacency matrix `(A + Aᵀ)/2`), the `4|V| × 4|V|` linearization
`hyperbolicRDLinearization` is Hurwitz stable and the nonlinear hyperbolic Brusselator system is
locally exponentially stable around `homogEq 1 (13 / 140)`. -/
theorem brusselatorFig1_symmetric_isHurwitzStable {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsNonnegWeightMatrix) (hAsym : A.IsSymm) :
    (hyperbolicRDLinearization ((13 / 10 : ℝ) - 1) 14 (-(13 / 10)) (-14)
      (1 / 2) (1 / 2) 2 1 A).IsHurwitzStable ∧
    (∀ r > (0 : ℝ), ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → ((V ⊕ V) ⊕ (V ⊕ V)) → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x
            (hyperbolicRDVectorField (brusselatorF (13 / 10) 14) (brusselatorG (13 / 10) 14)
              (1 / 2) (1 / 2) 2 1 A (x t))
            (Set.Ici 0) t) →
        ‖x 0 - homogEq brusselatorEqU (brusselatorEqV (13 / 10) 14)‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - homogEq brusselatorEqU (brusselatorEqV (13 / 10) 14)‖ < r ∧
          ‖x t - homogEq brusselatorEqU (brusselatorEqV (13 / 10) 14)‖ ≤
            K * Real.exp (-α * t) *
              ‖x 0 - homogEq brusselatorEqU (brusselatorEqV (13 / 10) 14)‖) := by
  have hmodes : ∀ Λ : ℂ, Polynomial.aeval Λ (networkLaplacian A).charpoly = 0 →
      (modeMainPoly ((13 / 10 : ℝ) - 1) 14 (-(13 / 10)) (-14)
        (1 / 2) (1 / 2) 2 1 Λ).IsComplexHurwitz := by
    intro Λ hΛ
    have him : Λ.im = 0 := im_eq_zero_of_isSymm_networkLaplacian hAsym hΛ
    have hre : Λ.re ≤ 0 := re_le_zero_of_aeval_charpoly_networkLaplacian hA hΛ
    set y : ℝ := -Λ.re
    have hy : 0 ≤ y := neg_nonneg.mpr hre
    have hΛre : Λ.re = -y := (neg_neg Λ.re).symm
    have hb2 : coeffB2 (1 / 2) (1 / 2) 2 1 Λ = 0 := by rw [coeffB2_def, him]; ring
    have hb3 : coeffB3 (1 / 2) (1 / 2) 2 1 Λ = 0 := by rw [coeffB3_def, him]; ring
    have hb4 : coeffB4 ((13 / 10 : ℝ) - 1) (-14) (1 / 2) (1 / 2) 2 1 Λ = 0 := by
      rw [coeffB4_def, him]; ring
    rw [modeMainPoly_eq_complexQuartic, coeffB1_def, hb2, hb3, hb4,
      Polynomial.isComplexHurwitz_iff,
      and_iff_right (Polynomial.complexQuartic_ne_zero _ _ _ _ _ _ _ _)]
    simp only [Polynomial.IsRoot.def]
    rw [Polynomial.forall_re_neg_of_complexQuartic_real_iff,
      coeffA1_def, coeffA2_def, coeffA3_def, coeffA4_def, him, hΛre]
    refine ⟨by norm_num, by nlinarith, by nlinarith [sq_nonneg y], by nlinarith [sq_nonneg y]⟩
  have hlin := (isHurwitzStable_hyperbolicRDLinearization_iff ((13 / 10 : ℝ) - 1) 14
    (-(13 / 10)) (-14) (1 / 2) (1 / 2) (by norm_num) (by norm_num) A).mpr hmodes
  refine ⟨hlin, fun r hr ↦ ?_⟩
  have hf0 := brusselatorF_eq_zero (13 / 10 : ℝ) (by norm_num : (14 : ℝ) ≠ 0)
  have hg0 := brusselatorG_eq_zero (13 / 10 : ℝ) (by norm_num : (14 : ℝ) ≠ 0)
  have hfd := hasFDerivAt_brusselatorF (13 / 10 : ℝ) (by norm_num : (14 : ℝ) ≠ 0)
  have hgd := hasFDerivAt_brusselatorG (13 / 10 : ℝ) (by norm_num : (14 : ℝ) ≠ 0)
  exact exists_ball_localExpDecay_hyperbolicRD hr hf0 hg0 hfd hgd
    (by norm_num) (by norm_num) hmodes

/-- **Directed Instability vs. Symmetrized Stability for `(1.3, 14, 0.5, 0.5, 2, 1)`**:
on `directedCycle4Blowup3Digraph` (`Fin 4 × Fin 3`), the symmetrized adjacency matrix
`A_sym = (A + Aᵀ)/2` is Hurwitz stable (and nonlinearly locally exponentially stable), whereas
the directed network has Laplacian eigenvalue `-3 + 3i` violating `modeDelta > 0`, making the
directed hyperbolic Brusselator system linearly unstable. -/
theorem brusselatorFig1_directedCycle4Blowup3_not_isHurwitzStable :
    (hyperbolicRDLinearization ((13 / 10 : ℝ) - 1) 14 (-(13 / 10)) (-14)
      (1 / 2) (1 / 2) 2 1
      ((1 / 2 : ℝ) • ((directedCycle4Blowup3Digraph.adjMatrix ℝ)ᵀ +
        directedCycle4Blowup3Digraph.adjMatrix ℝ))).IsHurwitzStable ∧
    ¬ (hyperbolicRDLinearization ((13 / 10 : ℝ) - 1) 14 (-(13 / 10)) (-14)
      (1 / 2) (1 / 2) 2 1 (directedCycle4Blowup3Digraph.adjMatrix ℝ)ᵀ).IsHurwitzStable := by
  classical
  let A := (directedCycle4Blowup3Digraph.adjMatrix ℝ)ᵀ
  let Asym : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℝ := (1 / 2 : ℝ) • (A + Aᵀ)
  have hAnneg : A.IsNonnegWeightMatrix := isNonnegWeightMatrix_transpose_adjMatrix _
  have hAsym_nneg : Asym.IsNonnegWeightMatrix := fun i j ↦ by
    simp only [Asym, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
    exact mul_nonneg (by norm_num) (add_nonneg (hAnneg i j) (hAnneg j i))
  have hAsym_sym : Asym.IsSymm := by
    ext i j
    simp [Asym, Matrix.transpose_apply, add_comm]
  have hsym := (brusselatorFig1_symmetric_isHurwitzStable hAsym_nneg hAsym_sym).1
  refine ⟨hsym, ?_⟩
  rw [isHurwitzStable_hyperbolicRDLinearization_routhHurwitz_iff ((13 / 10 : ℝ) - 1) 14
    (-(13 / 10)) (-14) (1 / 2) (1 / 2) (by norm_num) (by norm_num) A]
  intro h
  let w : Fin 4 × Fin 3 → ℂ := fun p ↦ match p.1 with
    | 0 => 1 | 1 => -Complex.I | 2 => -1 | 3 => Complex.I
  have hw_ne : w ≠ 0 := by
    intro h0
    have h00 := congrFun h0 ((0 : Fin 4), (0 : Fin 3))
    simp [w] at h00
  have hA_apply : ∀ p q : Fin 4 × Fin 3, A p q = if q.1 + 1 = p.1 then (1 : ℝ) else 0 := by
    intro p q
    simp [A, Digraph.adjMatrix_apply, directedCycle4Blowup3Digraph_adj]
  have hA_outWeight : ∀ p : Fin 4 × Fin 3, A.outWeight p = 3 := by
    rintro ⟨p1, p2⟩
    rw [Matrix.outWeight_def, Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_three]
    simp_rw [hA_apply]
    fin_cases p1 <;> norm_num
  have hL : ∀ p q : Fin 4 × Fin 3,
      ((networkLaplacian A).map (algebraMap ℝ ℂ)) p q =
        (if q.1 + 1 = p.1 then (1 : ℂ) else 0) - if p = q then (3 : ℂ) else 0 := by
    intro p q
    rw [Matrix.map_apply, Complex.coe_algebraMap, networkLaplacian_apply, hA_apply p q,
      hA_outWeight p]
    split_ifs with h1 h2 <;> simp
  have hw_eig : ((networkLaplacian A).map (algebraMap ℝ ℂ)) *ᵥ w =
      (-3 + 3 * Complex.I) • w := by
    ext ⟨i₁, i₂⟩
    simp only [Matrix.mulVec, dotProduct, hL, sub_mul, Finset.sum_sub_distrib,
      Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_three]
    fin_cases i₁ <;> fin_cases i₂ <;> apply Complex.ext <;>
      simp [w, Pi.smul_apply, smul_eq_mul] <;> norm_num
  have hspec : Polynomial.aeval (-3 + 3 * Complex.I) (networkLaplacian A).charpoly = 0 :=
    (aeval_charpoly_iff_exists_mulVec_eq_smul (networkLaplacian A) (-3 + 3 * Complex.I)).mpr
      ⟨w, hw_ne, hw_eig⟩
  have hdel := (h (-3 + 3 * Complex.I) hspec).2.2
  simp only [modeDelta_def, modeGamma_def, modeAlpha_def, modeUpsilon_def, modeBeta_def,
    modeEta_def, modeEpsilon_def, coeffA1_def, coeffB2_def, coeffA3_def, coeffB3_def,
    coeffA4_def, coeffB4_def, Complex.add_re, Complex.neg_re, Complex.re_ofNat, Complex.mul_re,
    Complex.I_re, Complex.im_ofNat, Complex.I_im, Complex.add_im, Complex.neg_im,
    Complex.mul_im] at hdel
  norm_num at hdel

end BrusselatorAndWitnesses

/-! ### 3. Source Discrepancy Counterexamples on Genuine Mode Polynomials and Carriers -/

section SourceErrataCounterexamples

/-- Variant of the real `λ¹` coefficient formula `ε (-g_v + f_u + (D_u + D_v) Λ.re)` with
inverted signs on `f_u` and `(D_u + D_v) Λ.re` compared to `coeffA3`. -/
noncomputable def sourceCoeffA3 (f_u g_v D_u D_v τ_u τ_v : ℝ) (Λ : ℂ) : ℝ :=
  (τ_u * τ_v)⁻¹ * (-g_v + f_u + (D_u + D_v) * Λ.re)

theorem sourceCoeffA3_def (f_u g_v D_u D_v τ_u τ_v : ℝ) (Λ : ℂ) :
    sourceCoeffA3 f_u g_v D_u D_v τ_u τ_v Λ =
      (τ_u * τ_v)⁻¹ * (-g_v + f_u + (D_u + D_v) * Λ.re) := rfl

/-- Variant of the real constant-term coefficient formula
`ε ((f_u D_v + g_v D_u) Λ.re + f_u g_v - f_v g_u + D_u D_v (Λ.re^2 + Λ.im^2))` with `+ Λ.im^2`
in place of `- Λ.im^2` compared to `coeffA4`. -/
noncomputable def sourceCoeffA4 (f_u f_v g_u g_v D_u D_v τ_u τ_v : ℝ) (Λ : ℂ) : ℝ :=
  (τ_u * τ_v)⁻¹ * ((f_u * D_v + g_v * D_u) * Λ.re + f_u * g_v - f_v * g_u +
    D_u * D_v * (Λ.re ^ 2 + Λ.im ^ 2))

theorem sourceCoeffA4_def (f_u f_v g_u g_v D_u D_v τ_u τ_v : ℝ) (Λ : ℂ) :
    sourceCoeffA4 f_u f_v g_u g_v D_u D_v τ_u τ_v Λ =
      (τ_u * τ_v)⁻¹ * ((f_u * D_v + g_v * D_u) * Λ.re + f_u * g_v - f_v * g_u +
        D_u * D_v * (Λ.re ^ 2 + Λ.im ^ 2)) := rfl

/-- Variant of the imaginary constant-term coefficient formula omitting the factor `2` on
`D_u D_v Λ.re Λ.im` compared to `coeffB4`. -/
noncomputable def sourceCoeffB4 (f_u g_v D_u D_v τ_u τ_v : ℝ) (Λ : ℂ) : ℝ :=
  (τ_u * τ_v)⁻¹ * ((g_v * D_u + f_u * D_v) * Λ.im + D_u * D_v * Λ.re * Λ.im)

theorem sourceCoeffB4_def (f_u g_v D_u D_v τ_u τ_v : ℝ) (Λ : ℂ) :
    sourceCoeffB4 f_u g_v D_u D_v τ_u τ_v Λ =
      (τ_u * τ_v)⁻¹ * ((g_v * D_u + f_u * D_v) * Λ.im + D_u * D_v * Λ.re * Λ.im) := rfl

/-- Variant of the first quartic stability invariant using `- Λ.im (D_u + D_v)^2` in place of
`- Λ.im^2 (τ_u D_v + τ_v D_u)^2` compared to `modeUpsilon`. -/
noncomputable def sourceUpsilon (f_u g_v D_u D_v τ_u τ_v : ℝ) (Λ : ℂ) : ℝ :=
  modeEpsilon τ_u τ_v * (τ_u + τ_v) *
      (τ_u + τ_v - g_v * τ_u ^ 2 - f_u * τ_v ^ 2 -
        τ_u ^ 2 * D_v * Λ.re - τ_v ^ 2 * D_u * Λ.re) -
    Λ.im * (D_u + D_v) ^ 2

theorem sourceUpsilon_def (f_u g_v D_u D_v τ_u τ_v : ℝ) (Λ : ℂ) :
    sourceUpsilon f_u g_v D_u D_v τ_u τ_v Λ =
      modeEpsilon τ_u τ_v * (τ_u + τ_v) *
          (τ_u + τ_v - g_v * τ_u ^ 2 - f_u * τ_v ^ 2 -
            τ_u ^ 2 * D_v * Λ.re - τ_v ^ 2 * D_u * Λ.re) -
        Λ.im * (D_u + D_v) ^ 2 := rfl

/-- Variant of the third quartic stability invariant using `(γ β - α)` in place of
`(γ β - α η) η` and `(a₁^2 b₄ - b₂ b₄)` inside `η` compared to `modeDelta`. -/
noncomputable def sourceCondiThree (f_u f_v g_u g_v D_u D_v τ_u τ_v : ℝ) (Λ : ℂ) : ℝ :=
  let a₁ := coeffA1 τ_u τ_v
  let b₂ := coeffB2 D_u D_v τ_u τ_v Λ
  let a₄ := coeffA4 f_u f_v g_u g_v D_u D_v τ_u τ_v Λ
  let b₄ := coeffB4 f_u g_v D_u D_v τ_u τ_v Λ
  let α := modeAlpha f_u g_v D_u D_v τ_u τ_v Λ
  let β := modeBeta f_u g_v D_u D_v τ_u τ_v Λ
  let γ := modeGamma f_u f_v g_u g_v D_u D_v τ_u τ_v Λ
  (γ * β - α) * (α ^ 2 * b₄ - (a₁ ^ 2 * b₄ - b₂ * b₄) * (α * b₂ - a₁ * β)) +
    (a₁ ^ 2 * a₄ - b₂ * b₄) * γ ^ 2

theorem sourceCondiThree_def (f_u f_v g_u g_v D_u D_v τ_u τ_v : ℝ) (Λ : ℂ) :
    sourceCondiThree f_u f_v g_u g_v D_u D_v τ_u τ_v Λ =
      (modeGamma f_u f_v g_u g_v D_u D_v τ_u τ_v Λ * modeBeta f_u g_v D_u D_v τ_u τ_v Λ -
          modeAlpha f_u g_v D_u D_v τ_u τ_v Λ) *
          (modeAlpha f_u g_v D_u D_v τ_u τ_v Λ ^ 2 * coeffB4 f_u g_v D_u D_v τ_u τ_v Λ -
            (coeffA1 τ_u τ_v ^ 2 * coeffB4 f_u g_v D_u D_v τ_u τ_v Λ -
              coeffB2 D_u D_v τ_u τ_v Λ * coeffB4 f_u g_v D_u D_v τ_u τ_v Λ) *
              (modeAlpha f_u g_v D_u D_v τ_u τ_v Λ * coeffB2 D_u D_v τ_u τ_v Λ -
                coeffA1 τ_u τ_v * modeBeta f_u g_v D_u D_v τ_u τ_v Λ)) +
        (coeffA1 τ_u τ_v ^ 2 * coeffA4 f_u f_v g_u g_v D_u D_v τ_u τ_v Λ -
          coeffB2 D_u D_v τ_u τ_v Λ * coeffB4 f_u g_v D_u D_v τ_u τ_v Λ) *
          modeGamma f_u f_v g_u g_v D_u D_v τ_u τ_v Λ ^ 2 := rfl

/-- Variant of the Brusselator activator kinetics `1 - (b - 1) u + c u^2 v` with `b - 1`
in place of `b + 1`. -/
def sourceBrusselatorF (b c u v : ℝ) : ℝ := 1 - (b - 1) * u + c * u ^ 2 * v

theorem sourceBrusselatorF_def (b c u v : ℝ) :
    sourceBrusselatorF b c u v = 1 - (b - 1) * u + c * u ^ 2 * v := rfl

/-- **Counterexamples Isolating Discrepant Formulas on Genuine Mode Polynomials and Carriers**:
every witness uses positive diffusivities and inertias, a Hurwitz-stable isolated Brusselator
equilibrium, and a genuine complex eigenvalue `Λ` of `networkLaplacian directedCycle4Matrix`:
1. `sourceCoeffA3`: at `(b, c) = (1, 3)`, `(D_u, D_v) = (1/2, 1/2)`, `(τ_u, τ_v) = (1, 1)`, and
   `Λ = -1 + i`, `modeMainPoly` is complex Hurwitz stable whereas replacing `coeffA3` by
   `sourceCoeffA3` produces a non-Hurwitz quartic.
2. `sourceCoeffA4`: at `(b, c) = (2, 5)`, `(D_u, D_v) = (1/2, 1/2)`, `(τ_u, τ_v) = (1, 1)`, and
   `Λ = -1 + i`, `modeMainPoly` is complex Hurwitz stable whereas replacing `coeffA4` by
   `sourceCoeffA4` produces a non-Hurwitz quartic.
3. `sourceCoeffB4`: at `(b, c) = (1, 2)`, `(D_u, D_v) = (1, 2)`, `(τ_u, τ_v) = (1/2, 1/2)`, and
   `Λ = -1 + i`, `modeMainPoly` is complex Hurwitz stable whereas replacing `coeffB4` by
   `sourceCoeffB4` produces a non-Hurwitz quartic.
4. `sourceUpsilon`: at `(b, c) = (1, 2)`, `(D_u, D_v) = (1, 2)`, `(τ_u, τ_v) = (2, 2)`, and
   `Λ = -1 - i`, `sourceUpsilon > 0` while `modeUpsilon < 0` and `modeMainPoly` is not complex
   Hurwitz stable.
5. `sourceCondiThree`: at `(b, c) = (1, 3)`, `(D_u, D_v) = (1, 1)`, `(τ_u, τ_v) = (1, 1)`, and
   `Λ = -1 + i`, `modeUpsilon > 0`, `modeGamma > 0`, and `sourceCondiThree > 0`, yet
   `modeDelta < 0` and `modeMainPoly` is not complex Hurwitz stable.
6. `sourceBrusselatorF`: for all `0 < b` and `0 < c`, `(1, b / c)` is an equilibrium of
   `(brusselatorF, brusselatorG)` whereas `sourceBrusselatorF b c 1 (b / c) = 2 ≠ 0`. -/
theorem source_errata_counterexamples :
    (let Λ : ℂ := -1 + Complex.I;
      (isolatedJacobian (0 : ℝ) 3 (-1) (-3)).IsHurwitzStable ∧
      Polynomial.aeval Λ (networkLaplacian directedCycle4Matrix).charpoly = 0 ∧
      (modeMainPoly 0 3 (-1) (-3) (1 / 2) (1 / 2) 1 1 Λ).IsComplexHurwitz ∧
      ¬ (Polynomial.complexQuartic
          (coeffA1 1 1) coeffB1
          (coeffA2 0 (-3) (1 / 2) (1 / 2) 1 1 Λ)
          (coeffB2 (1 / 2) (1 / 2) 1 1 Λ)
          (sourceCoeffA3 0 (-3) (1 / 2) (1 / 2) 1 1 Λ)
          (coeffB3 (1 / 2) (1 / 2) 1 1 Λ)
          (coeffA4 0 3 (-1) (-3) (1 / 2) (1 / 2) 1 1 Λ)
          (coeffB4 0 (-3) (1 / 2) (1 / 2) 1 1 Λ)).IsComplexHurwitz) ∧
    (let Λ : ℂ := -1 + Complex.I;
      (isolatedJacobian (1 : ℝ) 5 (-2) (-5)).IsHurwitzStable ∧
      Polynomial.aeval Λ (networkLaplacian directedCycle4Matrix).charpoly = 0 ∧
      (modeMainPoly 1 5 (-2) (-5) (1 / 2) (1 / 2) 1 1 Λ).IsComplexHurwitz ∧
      ¬ (Polynomial.complexQuartic
          (coeffA1 1 1) coeffB1
          (coeffA2 1 (-5) (1 / 2) (1 / 2) 1 1 Λ)
          (coeffB2 (1 / 2) (1 / 2) 1 1 Λ)
          (coeffA3 1 (-5) (1 / 2) (1 / 2) 1 1 Λ)
          (coeffB3 (1 / 2) (1 / 2) 1 1 Λ)
          (sourceCoeffA4 1 5 (-2) (-5) (1 / 2) (1 / 2) 1 1 Λ)
          (coeffB4 1 (-5) (1 / 2) (1 / 2) 1 1 Λ)).IsComplexHurwitz) ∧
    (let Λ : ℂ := -1 + Complex.I;
      (isolatedJacobian (0 : ℝ) 2 (-1) (-2)).IsHurwitzStable ∧
      Polynomial.aeval Λ (networkLaplacian directedCycle4Matrix).charpoly = 0 ∧
      (modeMainPoly 0 2 (-1) (-2) 1 2 (1 / 2) (1 / 2) Λ).IsComplexHurwitz ∧
      ¬ (Polynomial.complexQuartic
          (coeffA1 (1 / 2) (1 / 2)) coeffB1
          (coeffA2 0 (-2) 1 2 (1 / 2) (1 / 2) Λ)
          (coeffB2 1 2 (1 / 2) (1 / 2) Λ)
          (coeffA3 0 (-2) 1 2 (1 / 2) (1 / 2) Λ)
          (coeffB3 1 2 (1 / 2) (1 / 2) Λ)
          (coeffA4 0 2 (-1) (-2) 1 2 (1 / 2) (1 / 2) Λ)
          (sourceCoeffB4 0 (-2) 1 2 (1 / 2) (1 / 2) Λ)).IsComplexHurwitz) ∧
    (let Λ : ℂ := -1 - Complex.I;
      (isolatedJacobian (0 : ℝ) 2 (-1) (-2)).IsHurwitzStable ∧
      Polynomial.aeval Λ (networkLaplacian directedCycle4Matrix).charpoly = 0 ∧
      0 < sourceUpsilon 0 (-2) 1 2 2 2 Λ ∧
      modeUpsilon 0 (-2) 1 2 2 2 Λ < 0 ∧
      ¬ (modeMainPoly 0 2 (-1) (-2) 1 2 2 2 Λ).IsComplexHurwitz) ∧
    (let Λ : ℂ := -1 + Complex.I;
      (isolatedJacobian (0 : ℝ) 3 (-1) (-3)).IsHurwitzStable ∧
      Polynomial.aeval Λ (networkLaplacian directedCycle4Matrix).charpoly = 0 ∧
      0 < modeUpsilon 0 (-3) 1 1 1 1 Λ ∧
      0 < modeGamma 0 3 (-1) (-3) 1 1 1 1 Λ ∧
      0 < sourceCondiThree 0 3 (-1) (-3) 1 1 1 1 Λ ∧
      modeDelta 0 3 (-1) (-3) 1 1 1 1 Λ < 0 ∧
      ¬ (modeMainPoly 0 3 (-1) (-3) 1 1 1 1 Λ).IsComplexHurwitz) ∧
    (∀ {b c : ℝ}, 0 < b → 0 < c →
      brusselatorF b c brusselatorEqU (brusselatorEqV b c) = 0 ∧
      brusselatorG b c brusselatorEqU (brusselatorEqV b c) = 0 ∧
      sourceBrusselatorF b c brusselatorEqU (brusselatorEqV b c) = 2 ∧
      sourceBrusselatorF b c brusselatorEqU (brusselatorEqV b c) ≠ 0) := by
  have hiso02 : (isolatedJacobian (0 : ℝ) 2 (-1) (-2)).IsHurwitzStable := by
    rw [isolatedJacobian_isHurwitzStable_iff]; norm_num
  have hiso03 : (isolatedJacobian (0 : ℝ) 3 (-1) (-3)).IsHurwitzStable := by
    rw [isolatedJacobian_isHurwitzStable_iff]; norm_num
  have hiso15 : (isolatedJacobian (1 : ℝ) 5 (-2) (-5)).IsHurwitzStable := by
    rw [isolatedJacobian_isHurwitzStable_iff]; norm_num
  have hspec_p : Polynomial.aeval (-1 + Complex.I)
      (networkLaplacian directedCycle4Matrix).charpoly = 0 :=
    (aeval_charpoly_directedCycle4_iff (-1 + Complex.I)).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hspec_m : Polynomial.aeval (-1 - Complex.I)
      (networkLaplacian directedCycle4Matrix).charpoly = 0 :=
    (aeval_charpoly_directedCycle4_iff (-1 - Complex.I)).mpr (Or.inr (Or.inr (Or.inr rfl)))
  refine ⟨⟨hiso03, hspec_p, ?_, ?_⟩, ⟨hiso15, hspec_p, ?_, ?_⟩, ⟨hiso02, hspec_p, ?_, ?_⟩,
      ⟨hiso02, hspec_m, ?_, ?_, ?_⟩, ⟨hiso03, hspec_p, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [isComplexHurwitz_modeMainPoly_iff 0 3 (-1) (-3) (1 / 2) (1 / 2) (by norm_num) (by norm_num)]
    simp only [modeUpsilon_def, modeGamma_def, modeDelta_def, modeAlpha_def, modeBeta_def,
      modeEta_def, modeEpsilon_def, coeffA1_def, coeffB2_def, coeffA3_def, coeffB3_def,
      coeffA4_def, coeffB4_def, Complex.add_re, Complex.neg_re, Complex.one_re, Complex.I_re,
      Complex.add_im, Complex.neg_im, Complex.one_im, Complex.I_im]
    norm_num
  · rw [coeffB1_def, Polynomial.isComplexHurwitz_complexQuartic_iff, Polynomial.rhA11_def,
      Polynomial.rhA33_b1_zero]
    rintro ⟨_, _, hγ, _⟩
    simp only [sourceCoeffA3_def, coeffA1_def, coeffA2_def, coeffB2_def, coeffB3_def,
      coeffA4_def, coeffB4_def, Complex.add_re, Complex.neg_re, Complex.one_re, Complex.I_re,
      Complex.add_im, Complex.neg_im, Complex.one_im, Complex.I_im, Polynomial.rhA22_b1_zero,
      Polynomial.rhB32_b1_zero] at hγ
    norm_num at hγ
  · rw [isComplexHurwitz_modeMainPoly_iff 1 5 (-2) (-5) (1 / 2) (1 / 2) (by norm_num) (by norm_num)]
    simp only [modeUpsilon_def, modeGamma_def, modeDelta_def, modeAlpha_def, modeBeta_def,
      modeEta_def, modeEpsilon_def, coeffA1_def, coeffB2_def, coeffA3_def, coeffB3_def,
      coeffA4_def, coeffB4_def, Complex.add_re, Complex.neg_re, Complex.one_re, Complex.I_re,
      Complex.add_im, Complex.neg_im, Complex.one_im, Complex.I_im]
    norm_num
  · rw [coeffB1_def, Polynomial.isComplexHurwitz_complexQuartic_iff, Polynomial.rhA11_def,
      Polynomial.rhA44_b1_zero]
    rintro ⟨_, _, _, hΔ⟩
    simp only [sourceCoeffA4_def, coeffA1_def, coeffA2_def, coeffB2_def, coeffA3_def,
      coeffB3_def, coeffB4_def, Complex.add_re, Complex.neg_re, Complex.one_re, Complex.I_re,
      Complex.add_im, Complex.neg_im, Complex.one_im, Complex.I_im, Polynomial.rhA22_b1_zero,
      Polynomial.rhB32_b1_zero, Polynomial.rhA33_b1_zero, Polynomial.rhB43_b1_zero] at hΔ
    norm_num at hΔ
  · rw [isComplexHurwitz_modeMainPoly_iff 0 2 (-1) (-2) 1 2 (by norm_num) (by norm_num)]
    simp only [modeUpsilon_def, modeGamma_def, modeDelta_def, modeAlpha_def, modeBeta_def,
      modeEta_def, modeEpsilon_def, coeffA1_def, coeffB2_def, coeffA3_def, coeffB3_def,
      coeffA4_def, coeffB4_def, Complex.add_re, Complex.neg_re, Complex.one_re, Complex.I_re,
      Complex.add_im, Complex.neg_im, Complex.one_im, Complex.I_im]
    norm_num
  · rw [coeffB1_def, Polynomial.isComplexHurwitz_complexQuartic_iff, Polynomial.rhA11_def,
      Polynomial.rhA44_b1_zero]
    rintro ⟨_, _, _, hΔ⟩
    simp only [sourceCoeffB4_def, coeffA1_def, coeffA2_def, coeffB2_def, coeffA3_def,
      coeffB3_def, coeffA4_def, Complex.add_re, Complex.neg_re, Complex.one_re, Complex.I_re,
      Complex.add_im, Complex.neg_im, Complex.one_im, Complex.I_im, Polynomial.rhA22_b1_zero,
      Polynomial.rhB32_b1_zero, Polynomial.rhA33_b1_zero, Polynomial.rhB43_b1_zero] at hΔ
    norm_num at hΔ
  · simp only [sourceUpsilon_def, modeEpsilon_def, Complex.sub_re, Complex.neg_re,
      Complex.one_re, Complex.I_re, Complex.sub_im, Complex.neg_im, Complex.one_im, Complex.I_im]
    norm_num
  · simp only [modeUpsilon_def, modeEpsilon_def, Complex.sub_re, Complex.neg_re, Complex.one_re,
      Complex.I_re, Complex.sub_im, Complex.neg_im, Complex.one_im, Complex.I_im]
    norm_num
  · rw [isComplexHurwitz_modeMainPoly_iff 0 2 (-1) (-2) 1 2 (by norm_num) (by norm_num)]
    rintro ⟨hυ, _, _⟩
    simp only [modeUpsilon_def, modeEpsilon_def, Complex.sub_re, Complex.neg_re, Complex.one_re,
      Complex.I_re, Complex.sub_im, Complex.neg_im, Complex.one_im, Complex.I_im] at hυ
    norm_num at hυ
  · simp only [modeUpsilon_def, modeEpsilon_def, Complex.add_re, Complex.neg_re, Complex.one_re,
      Complex.I_re]
    norm_num
  · simp only [modeGamma_def, modeAlpha_def, modeUpsilon_def, modeBeta_def, modeEpsilon_def,
      coeffA1_def, coeffB2_def, coeffA3_def, coeffB3_def, coeffA4_def, coeffB4_def,
      Complex.add_re, Complex.neg_re, Complex.one_re, Complex.I_re, Complex.add_im,
      Complex.neg_im, Complex.one_im, Complex.I_im]
    norm_num
  · simp only [sourceCondiThree_def, modeGamma_def, modeAlpha_def, modeUpsilon_def, modeBeta_def,
      modeEpsilon_def, coeffA1_def, coeffB2_def, coeffA3_def, coeffB3_def, coeffA4_def,
      coeffB4_def, Complex.add_re, Complex.neg_re, Complex.one_re, Complex.I_re, Complex.add_im,
      Complex.neg_im, Complex.one_im, Complex.I_im]
    norm_num
  · simp only [modeDelta_def, modeGamma_def, modeAlpha_def, modeUpsilon_def, modeBeta_def,
      modeEta_def, modeEpsilon_def, coeffA1_def, coeffB2_def, coeffA3_def, coeffB3_def,
      coeffA4_def, coeffB4_def, Complex.add_re, Complex.neg_re, Complex.one_re, Complex.I_re,
      Complex.add_im, Complex.neg_im, Complex.one_im, Complex.I_im]
    norm_num
  · rw [isComplexHurwitz_modeMainPoly_iff 0 3 (-1) (-3) 1 1 (by norm_num) (by norm_num)]
    rintro ⟨_, _, hΔ⟩
    simp only [modeDelta_def, modeGamma_def, modeAlpha_def, modeUpsilon_def, modeBeta_def,
      modeEta_def, modeEpsilon_def, coeffA1_def, coeffB2_def, coeffA3_def, coeffB3_def,
      coeffA4_def, coeffB4_def, Complex.add_re, Complex.neg_re, Complex.one_re, Complex.I_re,
      Complex.add_im, Complex.neg_im, Complex.one_im, Complex.I_im] at hΔ
    norm_num at hΔ
  · intro b c _ hc
    refine ⟨brusselatorF_eq_zero b hc.ne', brusselatorG_eq_zero b hc.ne', ?_, ?_⟩
    · rw [sourceBrusselatorF_def, brusselatorEqU_def, brusselatorEqV_def]
      field_simp [hc.ne']
      ring
    · rw [sourceBrusselatorF_def, brusselatorEqU_def, brusselatorEqV_def]
      field_simp [hc.ne']
      ring_nf
      norm_num

end SourceErrataCounterexamples

end Papers.arxiv_2404_16252

end
