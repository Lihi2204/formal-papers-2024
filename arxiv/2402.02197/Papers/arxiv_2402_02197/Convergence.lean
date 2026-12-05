module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolás Ureña, Antonio M. Vargas,
   "Numerical solution to a Parabolic-ODE Solow model with spatial diffusion and
   technology-induced motility", arXiv:2402.02197, https://arxiv.org/abs/2402.02197. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Basic
public import Papers.arxiv_2402_02197.GFDMStencil2D
public import Papers.arxiv_2402_02197.Model
public import Papers.arxiv_2402_02197.Scheme

import PaperLib.NumericalAnalysis.TimeIntegration.DiscreteGronwall
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence of the 2D Explicit GFDM Scheme for the Parabolic-ODE Solow Model

Formalizes Section 3 Theorem 3.1 and Remark 3.2:
the discrete sup-norm error estimates, explicit stability coefficients `Φ₁`, `Φ₂`, `Ψ`, the
admissible time-step conditions `IsAdmissibleStep2D`, discrete Grönwall error bounds for the
technology ODE, the coupled capital contraction estimates, convergence (`Filter.Tendsto`), and the
domain-wide minimum star time-step bound.

## Main declarations

* `Papers.arxiv_2402_02197.maxGridAbs`: discrete `ℓ^∞` grid norm over `Fin N`.
* `Papers.arxiv_2402_02197.solowPhi1`, `Papers.arxiv_2402_02197.solowPhi2`,
  `Papers.arxiv_2402_02197.solowPsi`: explicit stability and coupling coefficients from
  , together with `Papers.arxiv_2402_02197.solowPhi1PaperLiteral`
  recording the source preprint's literal expression in line 324.
* `Papers.arxiv_2402_02197.IsAdmissibleStep2D`: stability hypotheses  and
  , with contraction equivalence `abs_one_sub_add_lt_one_iff` and minimum
  star step bound `exists_min_dt_admissible_2D` (Remark 3.2).
* `Papers.arxiv_2402_02197.error_A_global_le`: Grönwall bound for the forward-Euler technology
  ODE error via `discrete_gronwall_step_affine_exp`.
* `Papers.arxiv_2402_02197.solow_gfdm_convergence`,
  `Papers.arxiv_2402_02197.solow_gfdm_convergence_margin`,
  `Papers.arxiv_2402_02197.solow_gfdm_tendsto`: Theorem 3.1 convergence bounds and
  asymptotic convergence under mesh and time-step refinement.

## Source correspondence

* `arxivODE.tex` (`arXiv:2402.02197`):
  - Section 3 (`\label{thm}`, `\label{esquema2d7}`–
    `\label{esquema2d11}`, lines 256–343): `solowPhi1`, `solowPhi2`, `solowPsi`,
    `IsAdmissibleStep2D`, `error_A_step_le`, `error_A_global_le`, `error_k_one_step_eq`,
    `error_k_one_step_le`, `solow_gfdm_convergence`, `solow_gfdm_convergence_margin`,
    `solow_gfdm_tendsto`.
  - Section 3 Remark 3.2 (lines 344–346): `minStarBound`, `exists_min_dt_admissible_2D`.

## Formalization Notes

Lines 280, 306, 318, 324, 325–326, and 330 contain slips in the proof of Theorem 3.1: line 280
omits the `(n + 1)` factor on `∑_{k=0}^n ρ^k`; lines 306, 318, and 324 contain overline and sign
errors in `Φ₁`; line 325 flips the sign of `χ m_{00} k^n_0` and line 326 writes `k^n_0` for
`k^n_i` inside `Ψ`; and line 330 drops `k̃^n` multiplying `Δt Φ₂` as well as `Δt Ã^n Ψ + τ`.
`solowPhi1`, `solowPsi`, `error_A_global_le`, and `error_k_one_step_le` state the corrected
identities and bounds; `solowPhi1PaperLiteral` preserves the literal expression of line 324 for
verification in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2402_02197

noncomputable section

open Filter
open scoped Topology

/-! ### 1. Discrete Sup-Norm Over Point-Cloud Nodes -/

section GridNorm

variable {N : ℕ} [NeZero N]

/-- Discrete sup-norm `max_{j : Fin N} |v j|` on a nonempty `N`-node cloud. -/
def maxGridAbs (v : Fin N → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j ↦ |v j|

/-- Definitional characterization of `maxGridAbs`. -/
theorem maxGridAbs_def (v : Fin N → ℝ) :
    maxGridAbs v = Finset.univ.sup' Finset.univ_nonempty fun j ↦ |v j| := by
  rw [maxGridAbs]

/-- Every nodal absolute value is bounded by `maxGridAbs`. -/
theorem abs_le_maxGridAbs (v : Fin N → ℝ) (j : Fin N) : |v j| ≤ maxGridAbs v := by
  rw [maxGridAbs_def]
  exact Finset.le_sup' (fun i ↦ |v i|) (Finset.mem_univ j)

/-- Nonnegativity of `maxGridAbs`. -/
theorem maxGridAbs_nonneg (v : Fin N → ℝ) : 0 ≤ maxGridAbs v :=
  (abs_nonneg (v 0)).trans (abs_le_maxGridAbs v 0)

/-- Characterization `maxGridAbs v ≤ c ↔ ∀ j, |v j| ≤ c`. -/
theorem maxGridAbs_le_iff {v : Fin N → ℝ} {c : ℝ} :
    maxGridAbs v ≤ c ↔ ∀ j : Fin N, |v j| ≤ c := by
  rw [maxGridAbs_def, Finset.sup'_le_iff]
  constructor
  · intro h j
    exact h j (Finset.mem_univ j)
  · intro h j _
    exact h j

/-- `maxGridAbs 0 = 0`. -/
@[simp]
theorem maxGridAbs_zero : maxGridAbs (0 : Fin N → ℝ) = 0 := by
  apply le_antisymm
  · rw [maxGridAbs_le_iff]
    intro j
    simp
  · exact maxGridAbs_nonneg 0

end GridNorm

/-! ### 2. Stability Coefficients and Admissible Time-Step Conditions -/

section StabilityCoefficients

variable {s : ℕ}

/-- Corrected diagonal stability coefficient `Φ₁` in `1 - Δt (m₀₀ + Φ₁)` from
. -/
def solowPhi1 (S : Star2D s) (χ δ df_xi Abar₀ : ℝ) (Abar : Fin s → ℝ) : ℝ :=
  δ - Abar₀ * df_xi +
    χ * gfdmCenterWeights2D S 0 ^ 2 * Abar₀ +
    χ * gfdmCenterWeights2D S 1 ^ 2 * Abar₀ -
    χ * gfdmCenterWeights2D S 0 * ∑ i : Fin s, gfdmWeights2D S i 0 * Abar i -
    χ * gfdmCenterWeights2D S 1 * ∑ i : Fin s, gfdmWeights2D S i 1 * Abar i +
    χ * gfdmLap2D S Abar₀ Abar

/-- Definitional characterization of `solowPhi1`. -/
theorem solowPhi1_def (S : Star2D s) (χ δ df_xi Abar₀ : ℝ) (Abar : Fin s → ℝ) :
    solowPhi1 S χ δ df_xi Abar₀ Abar =
      δ - Abar₀ * df_xi +
        χ * gfdmCenterWeights2D S 0 ^ 2 * Abar₀ +
        χ * gfdmCenterWeights2D S 1 ^ 2 * Abar₀ -
        χ * gfdmCenterWeights2D S 0 * ∑ i : Fin s, gfdmWeights2D S i 0 * Abar i -
        χ * gfdmCenterWeights2D S 1 * ∑ i : Fin s, gfdmWeights2D S i 1 * Abar i +
        χ * gfdmLap2D S Abar₀ Abar := by
  rw [solowPhi1]

/-- Literal `Φ₁` expression written in line 324 of the source preprint (with missing overlines on
`A_i^n` and inverted signs on the `∑ m_{i1} A_i^n` and `gfdmLap2D` terms). -/
def solowPhi1PaperLiteral (S : Star2D s) (χ δ df_xi Abar₀ : ℝ) (A Abar : Fin s → ℝ) : ℝ :=
  δ - Abar₀ * df_xi +
    χ * gfdmCenterWeights2D S 0 ^ 2 * Abar₀ +
    χ * gfdmCenterWeights2D S 1 ^ 2 * Abar₀ +
    χ * gfdmCenterWeights2D S 0 * ∑ i : Fin s, gfdmWeights2D S i 0 * A i +
    χ * gfdmCenterWeights2D S 1 * ∑ i : Fin s, gfdmWeights2D S i 1 * A i -
    χ * gfdmLap2D S Abar₀ Abar

/-- Definitional characterization of `solowPhi1PaperLiteral`. -/
theorem solowPhi1PaperLiteral_def (S : Star2D s) (χ δ df_xi Abar₀ : ℝ)
    (A Abar : Fin s → ℝ) :
    solowPhi1PaperLiteral S χ δ df_xi Abar₀ A Abar =
      δ - Abar₀ * df_xi +
        χ * gfdmCenterWeights2D S 0 ^ 2 * Abar₀ +
        χ * gfdmCenterWeights2D S 1 ^ 2 * Abar₀ +
        χ * gfdmCenterWeights2D S 0 * ∑ i : Fin s, gfdmWeights2D S i 0 * A i +
        χ * gfdmCenterWeights2D S 1 * ∑ i : Fin s, gfdmWeights2D S i 1 * A i -
        χ * gfdmLap2D S Abar₀ Abar := by
  rw [solowPhi1PaperLiteral]

/-- Off-diagonal coupling coefficient `Φ₂` multiplying `Δt k̃^n` in . -/
def solowPhi2 (S : Star2D s) (χ Abar₀ : ℝ) (Abar : Fin s → ℝ) : ℝ :=
  ∑ i : Fin s, |gfdmLapWeight2D S i| +
    |χ * gfdmCenterWeights2D S 0 * Abar₀| * ∑ i : Fin s, |gfdmWeights2D S i 0| +
    |χ * gfdmCenterWeights2D S 1 * Abar₀| * ∑ i : Fin s, |gfdmWeights2D S i 1| +
    |χ| * (∑ i : Fin s, |gfdmWeights2D S i 0|) * |∑ i : Fin s, gfdmWeights2D S i 0 * Abar i| +
    |χ| * (∑ i : Fin s, |gfdmWeights2D S i 1|) * |∑ i : Fin s, gfdmWeights2D S i 1 * Abar i|

/-- Definitional characterization of `solowPhi2`. -/
theorem solowPhi2_def (S : Star2D s) (χ Abar₀ : ℝ) (Abar : Fin s → ℝ) :
    solowPhi2 S χ Abar₀ Abar =
      ∑ i : Fin s, |gfdmLapWeight2D S i| +
        |χ * gfdmCenterWeights2D S 0 * Abar₀| * ∑ i : Fin s, |gfdmWeights2D S i 0| +
        |χ * gfdmCenterWeights2D S 1 * Abar₀| * ∑ i : Fin s, |gfdmWeights2D S i 1| +
        |χ| * (∑ i : Fin s, |gfdmWeights2D S i 0|) * |∑ i : Fin s, gfdmWeights2D S i 0 * Abar i| +
        |χ| * (∑ i : Fin s, |gfdmWeights2D S i 1|) *
          |∑ i : Fin s, gfdmWeights2D S i 1 * Abar i| := by
  rw [solowPhi2]

/-- Nonnegativity of `solowPhi2`. -/
theorem solowPhi2_nonneg (S : Star2D s) (χ Abar₀ : ℝ) (Abar : Fin s → ℝ) :
    0 ≤ solowPhi2 S χ Abar₀ Abar := by
  rw [solowPhi2_def]
  positivity

/-- Corrected coupling coefficient `Ψ` multiplying `Δt Ã^n` in . -/
def solowPsi (S : Star2D s) (χ : ℝ) (f : ℝ → ℝ) (k₀ : ℝ) (k : Fin s → ℝ) : ℝ :=
  |f k₀ - χ * gfdmCenterWeights2D S 0 ^ 2 * k₀ - χ * gfdmCenterWeights2D S 1 ^ 2 * k₀ +
      χ * gfdmCenterWeights2D S 0 * ∑ i : Fin s, gfdmWeights2D S i 0 * k i +
      χ * gfdmCenterWeights2D S 1 * ∑ i : Fin s, gfdmWeights2D S i 1 * k i +
      χ * gfdmLapCenterWeight2D S * k₀| +
    |χ * gfdmCenterWeights2D S 0 * k₀| * ∑ i : Fin s, |gfdmWeights2D S i 0| +
    |χ * gfdmCenterWeights2D S 1 * k₀| * ∑ i : Fin s, |gfdmWeights2D S i 1| +
    |χ * ∑ i : Fin s, gfdmWeights2D S i 0 * k i| * ∑ i : Fin s, |gfdmWeights2D S i 0| +
    |χ * ∑ i : Fin s, gfdmWeights2D S i 1 * k i| * ∑ i : Fin s, |gfdmWeights2D S i 1| +
    |χ * k₀| * ∑ i : Fin s, |gfdmLapWeight2D S i|

/-- Definitional characterization of `solowPsi`. -/
theorem solowPsi_def (S : Star2D s) (χ : ℝ) (f : ℝ → ℝ) (k₀ : ℝ) (k : Fin s → ℝ) :
    solowPsi S χ f k₀ k =
      |f k₀ - χ * gfdmCenterWeights2D S 0 ^ 2 * k₀ - χ * gfdmCenterWeights2D S 1 ^ 2 * k₀ +
          χ * gfdmCenterWeights2D S 0 * ∑ i : Fin s, gfdmWeights2D S i 0 * k i +
          χ * gfdmCenterWeights2D S 1 * ∑ i : Fin s, gfdmWeights2D S i 1 * k i +
          χ * gfdmLapCenterWeight2D S * k₀| +
        |χ * gfdmCenterWeights2D S 0 * k₀| * ∑ i : Fin s, |gfdmWeights2D S i 0| +
        |χ * gfdmCenterWeights2D S 1 * k₀| * ∑ i : Fin s, |gfdmWeights2D S i 1| +
        |χ * ∑ i : Fin s, gfdmWeights2D S i 0 * k i| * ∑ i : Fin s, |gfdmWeights2D S i 0| +
        |χ * ∑ i : Fin s, gfdmWeights2D S i 1 * k i| * ∑ i : Fin s, |gfdmWeights2D S i 1| +
        |χ * k₀| * ∑ i : Fin s, |gfdmLapWeight2D S i| := by
  rw [solowPsi]

/-- Nonnegativity of `solowPsi`. -/
theorem solowPsi_nonneg (S : Star2D s) (χ : ℝ) (f : ℝ → ℝ) (k₀ : ℝ) (k : Fin s → ℝ) :
    0 ≤ solowPsi S χ f k₀ k := by
  rw [solowPsi_def]
  positivity

/-- Admissible time-step stability predicate combining  and :
`0 < m₀₀ + Φ₁ - Φ₂` and `Δt < 2 / (m₀₀ + Φ₁ + Φ₂)`. -/
def IsAdmissibleStep2D (m₀₀ Φ₁ Φ₂ Δt : ℝ) : Prop :=
  0 < m₀₀ + Φ₁ - Φ₂ ∧ Δt < 2 / (m₀₀ + Φ₁ + Φ₂)

/-- Definitional characterization of `IsAdmissibleStep2D`. -/
theorem isAdmissibleStep2D_def (m₀₀ Φ₁ Φ₂ Δt : ℝ) :
    IsAdmissibleStep2D m₀₀ Φ₁ Φ₂ Δt ↔
      0 < m₀₀ + Φ₁ - Φ₂ ∧ Δt < 2 / (m₀₀ + Φ₁ + Φ₂) := by
  rw [IsAdmissibleStep2D]

/-- Equivalence between the strict contraction condition `|1 - Δt (m₀₀ + Φ₁)| + Δt Φ₂ < 1`
and `IsAdmissibleStep2D m₀₀ Φ₁ Φ₂ Δt` ( and ). -/
theorem abs_one_sub_add_lt_one_iff {m₀₀ Φ₁ Φ₂ Δt : ℝ} (hΔt : 0 < Δt) (hΦ₂ : 0 ≤ Φ₂) :
    |1 - Δt * (m₀₀ + Φ₁)| + Δt * Φ₂ < 1 ↔ IsAdmissibleStep2D m₀₀ Φ₁ Φ₂ Δt := by
  rw [isAdmissibleStep2D_def]
  constructor
  · intro hlt
    have h1 : -(1 - Δt * Φ₂) < 1 - Δt * (m₀₀ + Φ₁) ∧
        1 - Δt * (m₀₀ + Φ₁) < 1 - Δt * Φ₂ := by
      have habs : |1 - Δt * (m₀₀ + Φ₁)| < 1 - Δt * Φ₂ := by linarith
      exact abs_lt.mp habs
    have hdiff : 0 < Δt * (m₀₀ + Φ₁ - Φ₂) := by linarith
    have hm1 : 0 < m₀₀ + Φ₁ - Φ₂ := (mul_pos_iff_of_pos_left hΔt).mp hdiff
    have hsum_pos : 0 < m₀₀ + Φ₁ + Φ₂ := by linarith
    have hmul2 : Δt * (m₀₀ + Φ₁ + Φ₂) < 2 := by linarith
    exact ⟨hm1, (lt_div_iff₀ hsum_pos).mpr hmul2⟩
  · rintro ⟨hm1, hm2⟩
    have hsum_pos : 0 < m₀₀ + Φ₁ + Φ₂ := by linarith
    have hmul2 : Δt * (m₀₀ + Φ₁ + Φ₂) < 2 := (lt_div_iff₀ hsum_pos).mp hm2
    have hdiff : 0 < Δt * (m₀₀ + Φ₁ - Φ₂) := mul_pos hΔt hm1
    have habs : |1 - Δt * (m₀₀ + Φ₁)| < 1 - Δt * Φ₂ := by
      rw [abs_lt]
      constructor <;> linarith
    linarith

/-- Quantitative stability margin estimate: if `c ≤ m₀₀ + Φ₁ - Φ₂` and
`Δt * (m₀₀ + Φ₁ + Φ₂ + c) ≤ 2`, then `|1 - Δt * (m₀₀ + Φ₁)| + Δt * Φ₂ ≤ 1 - c * Δt`. -/
theorem abs_one_sub_add_le_one_sub_of_margin {m₀₀ Φ₁ Φ₂ c Δt : ℝ}
    (hΔt : 0 ≤ Δt) (h1 : c ≤ m₀₀ + Φ₁ - Φ₂) (h2 : Δt * (m₀₀ + Φ₁ + Φ₂ + c) ≤ 2) :
    |1 - Δt * (m₀₀ + Φ₁)| + Δt * Φ₂ ≤ 1 - c * Δt := by
  have hdiff : c * Δt ≤ Δt * (m₀₀ + Φ₁ - Φ₂) := by
    nlinarith
  have habs : |1 - Δt * (m₀₀ + Φ₁)| ≤ 1 - c * Δt - Δt * Φ₂ := by
    rw [abs_le]
    constructor <;> nlinarith
  linarith

/-- Under the stability margin hypotheses with `0 ≤ Φ₂`, the contraction factor `1 - c * Δt`
is automatically nonnegative. -/
theorem one_sub_margin_mul_nonneg {m₀₀ Φ₁ Φ₂ c Δt : ℝ} (hΔt : 0 ≤ Δt) (hΦ₂ : 0 ≤ Φ₂)
    (h1 : c ≤ m₀₀ + Φ₁ - Φ₂) (h2 : Δt * (m₀₀ + Φ₁ + Φ₂ + c) ≤ 2) :
    0 ≤ 1 - c * Δt := by
  have hsum : 2 * c ≤ m₀₀ + Φ₁ + Φ₂ + c := by linarith
  have hmul : Δt * (2 * c) ≤ Δt * (m₀₀ + Φ₁ + Φ₂ + c) := mul_le_mul_of_nonneg_left hsum hΔt
  linarith

/-- Minimum time-step threshold `min_j 2 / (m₀₀ j + Φ₁ j + Φ₂ j)` across all stars of an
`N`-node cloud (Remark 3.2). -/
def minStarBound {N : ℕ} [NeZero N] (m₀₀ Φ₁ Φ₂ : Fin N → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun j ↦ 2 / (m₀₀ j + Φ₁ j + Φ₂ j)

/-- Definitional characterization of `minStarBound`. -/
theorem minStarBound_def {N : ℕ} [NeZero N] (m₀₀ Φ₁ Φ₂ : Fin N → ℝ) :
    minStarBound m₀₀ Φ₁ Φ₂ =
      Finset.univ.inf' Finset.univ_nonempty fun j ↦ 2 / (m₀₀ j + Φ₁ j + Φ₂ j) := by
  rw [minStarBound]

/-- Remark 3.2: if every star satisfies `0 ≤ Φ₂ j` and `0 < m₀₀ j + Φ₁ j - Φ₂ j`, then
`0 < minStarBound m₀₀ Φ₁ Φ₂` and any `Δt < minStarBound m₀₀ Φ₁ Φ₂` makes all stars admissible. -/
theorem exists_min_dt_admissible_2D {N : ℕ} [NeZero N] {m₀₀ Φ₁ Φ₂ : Fin N → ℝ}
    (hΦ₂ : ∀ j : Fin N, 0 ≤ Φ₂ j) (hhip1 : ∀ j : Fin N, 0 < m₀₀ j + Φ₁ j - Φ₂ j) :
    0 < minStarBound m₀₀ Φ₁ Φ₂ ∧
      ∀ Δt : ℝ, Δt < minStarBound m₀₀ Φ₁ Φ₂ →
        ∀ j : Fin N, IsAdmissibleStep2D (m₀₀ j) (Φ₁ j) (Φ₂ j) Δt := by
  have hpos_j : ∀ j : Fin N, 0 < 2 / (m₀₀ j + Φ₁ j + Φ₂ j) := by
    intro j
    have hsum : 0 < m₀₀ j + Φ₁ j + Φ₂ j := by linarith [hhip1 j, hΦ₂ j]
    positivity
  have hmin_pos : 0 < minStarBound m₀₀ Φ₁ Φ₂ := by
    rw [minStarBound_def, Finset.lt_inf'_iff]
    intro j _
    exact hpos_j j
  refine ⟨hmin_pos, fun Δt hΔt j ↦ ?_⟩
  rw [isAdmissibleStep2D_def]
  have hle : minStarBound m₀₀ Φ₁ Φ₂ ≤ 2 / (m₀₀ j + Φ₁ j + Φ₂ j) := by
    rw [minStarBound_def]
    exact Finset.inf'_le (fun i ↦ 2 / (m₀₀ i + Φ₁ i + Φ₂ i)) (Finset.mem_univ j)
  exact ⟨hhip1 j, hΔt.trans_le hle⟩

end StabilityCoefficients

/-! ### 3. Mean Value Bounds and Forward-Euler Technology ODE Error -/

section TechnologyError

/-- Lagrange mean value representation `f a - f b = deriv f ξ * (a - b)` for `ξ ∈ Set.uIcc a b`. -/
theorem exists_deriv_mul_sub_eq_sub {f : ℝ → ℝ} {a b : ℝ}
    (hfc : ContinuousOn f (Set.uIcc a b))
    (hfd : DifferentiableOn ℝ f (Set.Ioo (min a b) (max a b))) :
    ∃ ξ ∈ Set.uIcc a b, f a - f b = deriv f ξ * (a - b) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [Set.uIcc_of_le hab.le] at hfc ⊢
    rw [min_eq_left hab.le, max_eq_right hab.le] at hfd
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope f hab hfc hfd
    refine ⟨ξ, Set.Ioo_subset_Icc_self hξ, ?_⟩
    have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    rw [hslope]
    field_simp [hne]
    ring
  · refine ⟨a, Set.left_mem_uIcc, by simp⟩
  · rw [Set.uIcc_of_ge hba.le] at hfc ⊢
    rw [min_eq_right hba.le, max_eq_left hba.le] at hfd
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope f hba hfc hfd
    refine ⟨ξ, Set.Ioo_subset_Icc_self hξ, ?_⟩
    have hne : a - b ≠ 0 := sub_ne_zero.mpr hba.ne'
    rw [hslope]
    field_simp [hne]

/-- Mean value Lipschitz bound `|a * g a - b * g b| ≤ L * |a - b|` for `x ↦ x * g x` on
`Set.uIcc a b`. -/
theorem abs_mul_sub_mul_le_of_deriv_le {g : ℝ → ℝ} {a b L : ℝ}
    (hg : ∀ x ∈ Set.uIcc a b, DifferentiableAt ℝ g x)
    (hL : ∀ x ∈ Set.uIcc a b, |g x + x * deriv g x| ≤ L) :
    |a * g a - b * g b| ≤ L * |a - b| := by
  let h : ℝ → ℝ := fun x ↦ x * g x
  have hdiff : ∀ x ∈ Set.uIcc a b, DifferentiableAt ℝ h x := fun x hx ↦
    (differentiableAt_id).mul (hg x hx)
  have hderiv : ∀ x ∈ Set.uIcc a b, ‖deriv h x‖ ≤ L := by
    intro x hx
    have hhd : HasDerivAt h (1 * g x + x * deriv g x) x :=
      (hasDerivAt_id x).mul (hg x hx).hasDerivAt
    rw [Real.norm_eq_abs, hhd.deriv, one_mul]
    exact hL x hx
  have hmvt := (convex_uIcc a b).norm_image_sub_le_of_norm_deriv_le hdiff hderiv
    Set.right_mem_uIcc Set.left_mem_uIcc
  simpa [h, Real.norm_eq_abs] using hmvt

/-- Single-step growth inequality `Ã^{n+1} ≤ (1 + Δt L_A) Ã^n + Δt R_A` for the forward-Euler
technology ODE (`d = 0`). -/
theorem error_A_step_le {N s : ℕ} [NeZero N] {C : Cloud2D N s} {Δt χ δ : ℝ}
    {f : ℝ → ℝ} {gA : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {kbar Abar AExact : ℕ → Fin N → ℝ} {rA : ℕ → Fin N → ℝ} {LA RA : ℝ}
    (hkA_num : IsGFDMScheme2D C Δt χ δ 0 f gA kbar Abar)
    (hΔt : 0 < Δt) {n : ℕ}
    (hexact : ∀ j : Fin N,
      (AExact (n + 1) j - AExact n j) / Δt =
        AExact n j * gA (C.points j) (AExact n j) + rA n j)
    (hrA : ∀ j : Fin N, |rA n j| ≤ RA)
    (hg_diff : ∀ j : Fin N, ∀ x ∈ Set.uIcc (AExact n j) (Abar n j),
      DifferentiableAt ℝ (gA (C.points j)) x)
    (hLA : ∀ j : Fin N, ∀ x ∈ Set.uIcc (AExact n j) (Abar n j),
      |gA (C.points j) x + x * deriv (gA (C.points j)) x| ≤ LA) :
    maxGridAbs (fun j ↦ AExact (n + 1) j - Abar (n + 1) j) ≤
      (1 + Δt * LA) * maxGridAbs (fun j ↦ AExact n j - Abar n j) + Δt * RA := by
  rw [isGFDMScheme2D_def] at hkA_num
  rw [maxGridAbs_le_iff]
  intro j
  have hnum := (hkA_num n j).2
  rw [zero_mul, zero_add] at hnum
  have hex := hexact j
  have hid : AExact (n + 1) j - Abar (n + 1) j =
      (AExact n j - Abar n j) +
        Δt * (AExact n j * gA (C.points j) (AExact n j) -
          Abar n j * gA (C.points j) (Abar n j)) +
        Δt * rA n j := by
    have h1 : AExact (n + 1) j - AExact n j =
        Δt * (AExact n j * gA (C.points j) (AExact n j) + rA n j) :=
      ((div_eq_iff hΔt.ne').mp hex).trans (mul_comm _ _)
    have h2 : Abar (n + 1) j - Abar n j =
        Δt * (Abar n j * gA (C.points j) (Abar n j)) :=
      ((div_eq_iff hΔt.ne').mp hnum).trans (mul_comm _ _)
    linarith
  have hmvt := abs_mul_sub_mul_le_of_deriv_le (hg_diff j) (hLA j)
  have htri1 := abs_add_le
    ((AExact n j - Abar n j) +
      Δt * (AExact n j * gA (C.points j) (AExact n j) -
        Abar n j * gA (C.points j) (Abar n j)))
    (Δt * rA n j)
  have htri2 := abs_add_le (AExact n j - Abar n j)
    (Δt * (AExact n j * gA (C.points j) (AExact n j) -
      Abar n j * gA (C.points j) (Abar n j)))
  have habs_g : |Δt * (AExact n j * gA (C.points j) (AExact n j) -
      Abar n j * gA (C.points j) (Abar n j))| ≤ Δt * (LA * |AExact n j - Abar n j|) := by
    rw [abs_mul, abs_of_pos hΔt]
    exact mul_le_mul_of_nonneg_left hmvt hΔt.le
  have habs_r : |Δt * rA n j| ≤ Δt * RA := by
    rw [abs_mul, abs_of_pos hΔt]
    exact mul_le_mul_of_nonneg_left (hrA j) hΔt.le
  have hj_err : |AExact n j - Abar n j| ≤ maxGridAbs (fun i ↦ AExact n i - Abar n i) :=
    abs_le_maxGridAbs (fun i ↦ AExact n i - Abar n i) j
  have hLA_nn : 0 ≤ LA := by
    have hmem : AExact n j ∈ Set.uIcc (AExact n j) (Abar n j) := Set.left_mem_uIcc
    exact (abs_nonneg _).trans (hLA j (AExact n j) hmem)
  have hLA_err : Δt * (LA * |AExact n j - Abar n j|) ≤
      Δt * (LA * maxGridAbs (fun i ↦ AExact n i - Abar n i)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj_err hLA_nn) hΔt.le
  rw [hid]
  linarith

/-- Global discrete Grönwall bound for the forward-Euler technology ODE error on `m * Δt ≤ T`,
proved via `discrete_gronwall_step_affine_exp`. -/
theorem error_A_global_le {N s : ℕ} [NeZero N] {C : Cloud2D N s} {Δt χ δ : ℝ}
    {f : ℝ → ℝ} {gA : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {kbar Abar AExact : ℕ → Fin N → ℝ} {rA : ℕ → Fin N → ℝ} {LA RA T : ℝ} {M : ℕ}
    (hkA_num : IsGFDMScheme2D C Δt χ δ 0 f gA kbar Abar)
    (hΔt : 0 < Δt)
    (hexact : ∀ n < M, ∀ j : Fin N,
      (AExact (n + 1) j - AExact n j) / Δt =
        AExact n j * gA (C.points j) (AExact n j) + rA n j)
    (hrA : ∀ n < M, ∀ j : Fin N, |rA n j| ≤ RA)
    (hg_diff : ∀ n < M, ∀ j : Fin N, ∀ x ∈ Set.uIcc (AExact n j) (Abar n j),
      DifferentiableAt ℝ (gA (C.points j)) x)
    (hLA : ∀ n < M, ∀ j : Fin N, ∀ x ∈ Set.uIcc (AExact n j) (Abar n j),
      |gA (C.points j) x + x * deriv (gA (C.points j)) x| ≤ LA)
    (hLA_nn : 0 ≤ LA) (hRA_nn : 0 ≤ RA)
    {m : ℕ} (hmM : m ≤ M) (hmT : (m : ℝ) * Δt ≤ T) :
    maxGridAbs (fun j ↦ AExact m j - Abar m j) ≤
      Real.exp (T * LA) * (maxGridAbs (fun j ↦ AExact 0 j - Abar 0 j) + T * RA) := by
  let E : ℕ → ℝ := fun n ↦ maxGridAbs (fun j ↦ AExact n j - Abar n j)
  have hstep : ∀ n < M, E (n + 1) ≤ (1 + Δt * LA) * E n + Δt * RA := by
    intro n hn
    exact error_A_step_le hkA_num hΔt (hexact n hn) (hrA n hn) (hg_diff n hn) (hLA n hn)
  have hgron := discrete_gronwall_step_affine_exp (E := E) (a := Δt * LA) (b := Δt * RA)
    (maxGridAbs_nonneg _) (mul_nonneg hΔt.le hLA_nn) (mul_nonneg hΔt.le hRA_nn) hstep m hmM
  have hexp_le : Real.exp ((m : ℝ) * (Δt * LA)) ≤ Real.exp (T * LA) := by
    apply Real.exp_le_exp.mpr
    calc (m : ℝ) * (Δt * LA) = ((m : ℝ) * Δt) * LA := by ring
      _ ≤ T * LA := mul_le_mul_of_nonneg_right hmT hLA_nn
  have hrhs_le : E 0 + (m : ℝ) * (Δt * RA) ≤ E 0 + T * RA := by
    have hmul : (m : ℝ) * (Δt * RA) ≤ T * RA := by
      calc (m : ℝ) * (Δt * RA) = ((m : ℝ) * Δt) * RA := by ring
        _ ≤ T * RA := mul_le_mul_of_nonneg_right hmT hRA_nn
    linarith
  have hbase_nn : 0 ≤ E 0 + (m : ℝ) * (Δt * RA) := by
    exact add_nonneg (maxGridAbs_nonneg _) (mul_nonneg (Nat.cast_nonneg m)
      (mul_nonneg hΔt.le hRA_nn))
  calc E m ≤ Real.exp ((m : ℝ) * (Δt * LA)) * (E 0 + (m : ℝ) * (Δt * RA)) := hgron
    _ ≤ Real.exp (T * LA) * (E 0 + (m : ℝ) * (Δt * RA)) :=
        mul_le_mul_of_nonneg_right hexp_le hbase_nn
    _ ≤ Real.exp (T * LA) * (E 0 + T * RA) :=
        mul_le_mul_of_nonneg_left hrhs_le (Real.exp_pos _).le

end TechnologyError

/-! ### 4. Coupled Capital Error Expansion and Theorem 3.1 Convergence -/

section CapitalConvergence

private lemma sum_abs_mul_le {s : ℕ} (w e : Fin s → ℝ) (B : ℝ) (he : ∀ i : Fin s, |e i| ≤ B) :
    |∑ i : Fin s, w i * e i| ≤ (∑ i : Fin s, |w i|) * B := by
  calc |∑ i : Fin s, w i * e i| ≤ ∑ i : Fin s, |w i * e i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin s, |w i| * |e i| := Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
    _ ≤ ∑ i : Fin s, |w i| * B :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (he i) (abs_nonneg _)
    _ = (∑ i : Fin s, |w i|) * B := (Finset.sum_mul _ _ _).symm

/-- Exact one-step capital error expansion identity at node `j` (`\label{esquema2d10}`–
`\label{esquema2d11}`), correcting sign and overline slips in the source preprint. -/
theorem error_k_one_step_eq {N s : ℕ} {C : Cloud2D N s} {Δt χ δ : ℝ}
    {f : ℝ → ℝ} {gA : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {kbar Abar kExact AExact : ℕ → Fin N → ℝ} {n : ℕ} {j : Fin N} {rk df_xi : ℝ}
    (hkA_num : IsGFDMScheme2D C Δt χ δ 0 f gA kbar Abar)
    (hΔt : Δt ≠ 0)
    (h_exact :
      (kExact (n + 1) j - kExact n j) / Δt =
        gfdmLap2D (C.star j) (kExact n j) (C.nbrValues (kExact n) j) +
          gfdmFlux2D (C.star j) χ (kExact n j) (C.nbrValues (kExact n) j)
            (AExact n j) (C.nbrValues (AExact n) j) +
          AExact n j * f (kExact n j) - δ * kExact n j + rk)
    (hf_mv : f (kExact n j) - f (kbar n j) = df_xi * (kExact n j - kbar n j)) :
    let S := C.star j
    let k₀ := kExact n j
    let k := C.nbrValues (kExact n) j
    let kbar₀ := kbar n j
    let kbarN := C.nbrValues (kbar n) j
    let A₀ := AExact n j
    let A := C.nbrValues (AExact n) j
    let Abar₀ := Abar n j
    let AbarN := C.nbrValues (Abar n) j
    let dk0 := k₀ - kbar₀
    let dk := fun i ↦ k i - kbarN i
    let dA0 := A₀ - Abar₀
    let dA := fun i ↦ A i - AbarN i
    kExact (n + 1) j - kbar (n + 1) j =
      (1 - Δt * (gfdmLapCenterWeight2D S + solowPhi1 S χ δ df_xi Abar₀ AbarN)) * dk0 +
        Δt * (∑ i : Fin s, gfdmLapWeight2D S i * dk i -
          χ * gfdmDx2D S Abar₀ AbarN * ∑ i : Fin s, gfdmWeights2D S i 0 * dk i -
          χ * gfdmDy2D S Abar₀ AbarN * ∑ i : Fin s, gfdmWeights2D S i 1 * dk i) +
        Δt * ((f k₀ + χ * gfdmCenterWeights2D S 0 * gfdmDx2D S k₀ k +
            χ * gfdmCenterWeights2D S 1 * gfdmDy2D S k₀ k +
            χ * gfdmLapCenterWeight2D S * k₀) * dA0 -
          χ * gfdmDx2D S k₀ k * ∑ i : Fin s, gfdmWeights2D S i 0 * dA i -
          χ * gfdmDy2D S k₀ k * ∑ i : Fin s, gfdmWeights2D S i 1 * dA i -
          χ * k₀ * ∑ i : Fin s, gfdmLapWeight2D S i * dA i) +
        Δt * rk := by
  intro S k₀ k kbar₀ kbarN A₀ A Abar₀ AbarN dk0 dk dA0 dA
  rw [isGFDMScheme2D_def] at hkA_num
  have hnum := (hkA_num n j).1
  have hk_ex : kExact (n + 1) j - kExact n j =
      Δt * (gfdmLap2D S k₀ k + gfdmFlux2D S χ k₀ k A₀ A + A₀ * f k₀ - δ * k₀ + rk) :=
    ((div_eq_iff hΔt).mp h_exact).trans (mul_comm _ _)
  have hk_nm : kbar (n + 1) j - kbar n j =
      Δt * (gfdmLap2D S kbar₀ kbarN + gfdmFlux2D S χ kbar₀ kbarN Abar₀ AbarN +
        Abar₀ * f kbar₀ - δ * kbar₀) :=
    ((div_eq_iff hΔt).mp hnum).trans (mul_comm _ _)
  have hlap_sub : gfdmLap2D S k₀ k - gfdmLap2D S kbar₀ kbarN =
      -(gfdmLapCenterWeight2D S) * dk0 + ∑ i : Fin s, gfdmLapWeight2D S i * dk i := by
    rw [gfdmLap2D_def, gfdmLap2D_def]
    have hsum : ∑ i : Fin s, gfdmLapWeight2D S i * k i -
        ∑ i : Fin s, gfdmLapWeight2D S i * kbarN i =
        ∑ i : Fin s, gfdmLapWeight2D S i * dk i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [dk]
      ring
    dsimp only [dk0]
    linarith
  have hflux_sub := gfdmFlux2D_sub S χ k₀ kbar₀ k kbarN A₀ Abar₀ A AbarN
  have hdxk : gfdmDx2D S (k₀ - kbar₀) dk =
      -(gfdmCenterWeights2D S 0) * dk0 + ∑ i : Fin s, gfdmWeights2D S i 0 * dk i := by
    rw [gfdmDx2D_def, gfdmPartial2D_def]
  have hdyk : gfdmDy2D S (k₀ - kbar₀) dk =
      -(gfdmCenterWeights2D S 1) * dk0 + ∑ i : Fin s, gfdmWeights2D S i 1 * dk i := by
    rw [gfdmDy2D_def, gfdmPartial2D_def]
  have hdxA : gfdmDx2D S (A₀ - Abar₀) dA =
      -(gfdmCenterWeights2D S 0) * dA0 + ∑ i : Fin s, gfdmWeights2D S i 0 * dA i := by
    rw [gfdmDx2D_def, gfdmPartial2D_def]
  have hdyA : gfdmDy2D S (A₀ - Abar₀) dA =
      -(gfdmCenterWeights2D S 1) * dA0 + ∑ i : Fin s, gfdmWeights2D S i 1 * dA i := by
    rw [gfdmDy2D_def, gfdmPartial2D_def]
  have hlapA : gfdmLap2D S (A₀ - Abar₀) dA =
      -(gfdmLapCenterWeight2D S) * dA0 + ∑ i : Fin s, gfdmLapWeight2D S i * dA i := by
    rw [gfdmLap2D_def]
  have hdxAbar : gfdmDx2D S Abar₀ AbarN =
      -(gfdmCenterWeights2D S 0) * Abar₀ + ∑ i : Fin s, gfdmWeights2D S i 0 * AbarN i := by
    rw [gfdmDx2D_def, gfdmPartial2D_def]
  have hdyAbar : gfdmDy2D S Abar₀ AbarN =
      -(gfdmCenterWeights2D S 1) * Abar₀ + ∑ i : Fin s, gfdmWeights2D S i 1 * AbarN i := by
    rw [gfdmDy2D_def, gfdmPartial2D_def]
  have hprod : A₀ * f k₀ - Abar₀ * f kbar₀ = dA0 * f k₀ + Abar₀ * (df_xi * dk0) := by
    have h1 : A₀ * f k₀ - Abar₀ * f kbar₀ = (A₀ - Abar₀) * f k₀ + Abar₀ * (f k₀ - f kbar₀) := by
      ring
    rw [h1, hf_mv]
  have hsub_k : kExact (n + 1) j - kbar (n + 1) j =
      dk0 + Δt * ((gfdmLap2D S k₀ k - gfdmLap2D S kbar₀ kbarN) +
        (gfdmFlux2D S χ k₀ k A₀ A - gfdmFlux2D S χ kbar₀ kbarN Abar₀ AbarN) +
        (A₀ * f k₀ - Abar₀ * f kbar₀) - δ * dk0 + rk) := by
    dsimp only [dk0, kbar₀, k₀]
    linarith
  rw [hsub_k, hlap_sub, hflux_sub, hprod, solowPhi1_def]
  change dk0 + Δt * (-(gfdmLapCenterWeight2D S) * dk0 + ∑ i, gfdmLapWeight2D S i * dk i +
        (-χ * (gfdmDx2D S (k₀ - kbar₀) dk * gfdmDx2D S Abar₀ AbarN +
              gfdmDx2D S k₀ k * gfdmDx2D S (A₀ - Abar₀) dA +
              (gfdmDy2D S (k₀ - kbar₀) dk * gfdmDy2D S Abar₀ AbarN +
                gfdmDy2D S k₀ k * gfdmDy2D S (A₀ - Abar₀) dA)) -
          χ * ((k₀ - kbar₀) * gfdmLap2D S Abar₀ AbarN + k₀ * gfdmLap2D S (A₀ - Abar₀) dA)) +
        (dA0 * f k₀ + Abar₀ * (df_xi * dk0)) - δ * dk0 + rk) = _
  rw [hdxk, hdyk, hdxA, hdyA, hlapA]
  have hk0_eq : k₀ - kbar₀ = dk0 := rfl
  have hA0_eq : A₀ - Abar₀ = dA0 := rfl
  rw [hdxAbar, hdyAbar]
  ring

/-- Pointwise contraction-coupling bound for `|kExact (n + 1) j - kbar (n + 1) j|` in terms of
`solowPhi1`, `solowPhi2`, and `solowPsi`. -/
theorem error_k_one_step_le {N s : ℕ} [NeZero N] {C : Cloud2D N s} {Δt χ δ : ℝ}
    {f : ℝ → ℝ} {gA : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {kbar Abar kExact AExact : ℕ → Fin N → ℝ} {n : ℕ} {j : Fin N} {rk df_xi Rk : ℝ}
    (hkA_num : IsGFDMScheme2D C Δt χ δ 0 f gA kbar Abar)
    (hΔt : 0 < Δt)
    (h_exact :
      (kExact (n + 1) j - kExact n j) / Δt =
        gfdmLap2D (C.star j) (kExact n j) (C.nbrValues (kExact n) j) +
          gfdmFlux2D (C.star j) χ (kExact n j) (C.nbrValues (kExact n) j)
            (AExact n j) (C.nbrValues (AExact n) j) +
          AExact n j * f (kExact n j) - δ * kExact n j + rk)
    (hrk : |rk| ≤ Rk)
    (hf_mv : f (kExact n j) - f (kbar n j) = df_xi * (kExact n j - kbar n j)) :
    let S := C.star j
    let Φ₁ := solowPhi1 S χ δ df_xi (Abar n j) (C.nbrValues (Abar n) j)
    let Φ₂ := solowPhi2 S χ (Abar n j) (C.nbrValues (Abar n) j)
    let Ψ := solowPsi S χ f (kExact n j) (C.nbrValues (kExact n) j)
    |kExact (n + 1) j - kbar (n + 1) j| ≤
      (|1 - Δt * (gfdmLapCenterWeight2D S + Φ₁)| + Δt * Φ₂) *
          maxGridAbs (fun i ↦ kExact n i - kbar n i) +
        Δt * (Ψ * maxGridAbs (fun i ↦ AExact n i - Abar n i) + Rk) := by
  intro S Φ₁ Φ₂ Ψ
  let dkMax := maxGridAbs (fun i ↦ kExact n i - kbar n i)
  let dAMax := maxGridAbs (fun i ↦ AExact n i - Abar n i)
  let k₀ := kExact n j
  let k := C.nbrValues (kExact n) j
  let Abar₀ := Abar n j
  let AbarN := C.nbrValues (Abar n) j
  let dk : Fin s → ℝ := fun i ↦ k i - C.nbrValues (kbar n) j i
  let dA : Fin s → ℝ := fun i ↦ C.nbrValues (AExact n) j i - AbarN i
  have hk_bdd : ∀ i : Fin s, |dk i| ≤ dkMax := fun i ↦ by
    simpa [dk, k, Cloud2D.nbrValues_apply] using
      abs_le_maxGridAbs (fun p ↦ kExact n p - kbar n p) (C.nbr j i)
  have hA_bdd : ∀ i : Fin s, |dA i| ≤ dAMax := fun i ↦ by
    simpa [dA, AbarN, Cloud2D.nbrValues_apply] using
      abs_le_maxGridAbs (fun p ↦ AExact n p - Abar n p) (C.nbr j i)
  have hk0_bdd : |k₀ - kbar n j| ≤ dkMax :=
    abs_le_maxGridAbs (fun p ↦ kExact n p - kbar n p) j
  have hA0_bdd : |AExact n j - Abar₀| ≤ dAMax :=
    abs_le_maxGridAbs (fun p ↦ AExact n p - Abar n p) j
  have hid := error_k_one_step_eq hkA_num hΔt.ne' h_exact hf_mv
  dsimp only at hid
  rw [hid]
  have h1 : |(1 - Δt * (gfdmLapCenterWeight2D S + Φ₁)) * (k₀ - kbar n j)| ≤
      |1 - Δt * (gfdmLapCenterWeight2D S + Φ₁)| * dkMax := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hk0_bdd (abs_nonneg _)
  have h2_0 : |∑ i : Fin s, gfdmLapWeight2D S i * dk i| ≤
      (∑ i : Fin s, |gfdmLapWeight2D S i|) * dkMax :=
    sum_abs_mul_le _ dk dkMax hk_bdd
  have h2_x : |χ * gfdmDx2D S Abar₀ AbarN * ∑ i : Fin s, gfdmWeights2D S i 0 * dk i| ≤
      (|χ * gfdmCenterWeights2D S 0 * Abar₀| * ∑ i : Fin s, |gfdmWeights2D S i 0| +
        |χ| * (∑ i : Fin s, |gfdmWeights2D S i 0|) *
          |∑ i : Fin s, gfdmWeights2D S i 0 * AbarN i|) * dkMax := by
    have hdx_eq : χ * gfdmDx2D S Abar₀ AbarN =
        -(χ * gfdmCenterWeights2D S 0 * Abar₀) +
          χ * ∑ i : Fin s, gfdmWeights2D S i 0 * AbarN i := by
      rw [gfdmDx2D_def, gfdmPartial2D_def]
      ring
    have hdx_le : |χ * gfdmDx2D S Abar₀ AbarN| ≤
        |χ * gfdmCenterWeights2D S 0 * Abar₀| +
          |χ| * |∑ i : Fin s, gfdmWeights2D S i 0 * AbarN i| := by
      rw [hdx_eq]
      calc |-(χ * gfdmCenterWeights2D S 0 * Abar₀) +
              χ * ∑ i : Fin s, gfdmWeights2D S i 0 * AbarN i|
          ≤ |-(χ * gfdmCenterWeights2D S 0 * Abar₀)| +
              |χ * ∑ i : Fin s, gfdmWeights2D S i 0 * AbarN i| := abs_add_le _ _
        _ = |χ * gfdmCenterWeights2D S 0 * Abar₀| +
              |χ| * |∑ i : Fin s, gfdmWeights2D S i 0 * AbarN i| := by
            rw [abs_neg]
            congr 1
            exact abs_mul _ _
    have hsum_le : |∑ i : Fin s, gfdmWeights2D S i 0 * dk i| ≤
        (∑ i : Fin s, |gfdmWeights2D S i 0|) * dkMax :=
      sum_abs_mul_le _ dk dkMax hk_bdd
    rw [abs_mul]
    calc |χ * gfdmDx2D S Abar₀ AbarN| * |∑ i : Fin s, gfdmWeights2D S i 0 * dk i|
        ≤ (|χ * gfdmCenterWeights2D S 0 * Abar₀| +
            |χ| * |∑ i : Fin s, gfdmWeights2D S i 0 * AbarN i|) *
            ((∑ i : Fin s, |gfdmWeights2D S i 0|) * dkMax) :=
          mul_le_mul hdx_le hsum_le (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have h2_y : |χ * gfdmDy2D S Abar₀ AbarN * ∑ i : Fin s, gfdmWeights2D S i 1 * dk i| ≤
      (|χ * gfdmCenterWeights2D S 1 * Abar₀| * ∑ i : Fin s, |gfdmWeights2D S i 1| +
        |χ| * (∑ i : Fin s, |gfdmWeights2D S i 1|) *
          |∑ i : Fin s, gfdmWeights2D S i 1 * AbarN i|) * dkMax := by
    have hdy_eq : χ * gfdmDy2D S Abar₀ AbarN =
        -(χ * gfdmCenterWeights2D S 1 * Abar₀) +
          χ * ∑ i : Fin s, gfdmWeights2D S i 1 * AbarN i := by
      rw [gfdmDy2D_def, gfdmPartial2D_def]
      ring
    have hdy_le : |χ * gfdmDy2D S Abar₀ AbarN| ≤
        |χ * gfdmCenterWeights2D S 1 * Abar₀| +
          |χ| * |∑ i : Fin s, gfdmWeights2D S i 1 * AbarN i| := by
      rw [hdy_eq]
      calc |-(χ * gfdmCenterWeights2D S 1 * Abar₀) +
              χ * ∑ i : Fin s, gfdmWeights2D S i 1 * AbarN i|
          ≤ |-(χ * gfdmCenterWeights2D S 1 * Abar₀)| +
              |χ * ∑ i : Fin s, gfdmWeights2D S i 1 * AbarN i| := abs_add_le _ _
        _ = |χ * gfdmCenterWeights2D S 1 * Abar₀| +
              |χ| * |∑ i : Fin s, gfdmWeights2D S i 1 * AbarN i| := by
            rw [abs_neg]
            congr 1
            exact abs_mul _ _
    have hsum_le : |∑ i : Fin s, gfdmWeights2D S i 1 * dk i| ≤
        (∑ i : Fin s, |gfdmWeights2D S i 1|) * dkMax :=
      sum_abs_mul_le _ dk dkMax hk_bdd
    rw [abs_mul]
    calc |χ * gfdmDy2D S Abar₀ AbarN| * |∑ i : Fin s, gfdmWeights2D S i 1 * dk i|
        ≤ (|χ * gfdmCenterWeights2D S 1 * Abar₀| +
            |χ| * |∑ i : Fin s, gfdmWeights2D S i 1 * AbarN i|) *
            ((∑ i : Fin s, |gfdmWeights2D S i 1|) * dkMax) :=
          mul_le_mul hdy_le hsum_le (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have h2 : |Δt * (∑ i : Fin s, gfdmLapWeight2D S i * dk i -
        χ * gfdmDx2D S Abar₀ AbarN * ∑ i : Fin s, gfdmWeights2D S i 0 * dk i -
        χ * gfdmDy2D S Abar₀ AbarN * ∑ i : Fin s, gfdmWeights2D S i 1 * dk i)| ≤
      Δt * Φ₂ * dkMax := by
    rw [abs_mul, abs_of_pos hΔt]
    have htriA := abs_sub
      (∑ i : Fin s, gfdmLapWeight2D S i * dk i -
        χ * gfdmDx2D S Abar₀ AbarN * ∑ i : Fin s, gfdmWeights2D S i 0 * dk i)
      (χ * gfdmDy2D S Abar₀ AbarN * ∑ i : Fin s, gfdmWeights2D S i 1 * dk i)
    have htriB := abs_sub (∑ i : Fin s, gfdmLapWeight2D S i * dk i)
      (χ * gfdmDx2D S Abar₀ AbarN * ∑ i : Fin s, gfdmWeights2D S i 0 * dk i)
    have hinner : |∑ i : Fin s, gfdmLapWeight2D S i * dk i -
        χ * gfdmDx2D S Abar₀ AbarN * ∑ i : Fin s, gfdmWeights2D S i 0 * dk i -
        χ * gfdmDy2D S Abar₀ AbarN * ∑ i : Fin s, gfdmWeights2D S i 1 * dk i| ≤
        Φ₂ * dkMax := by
      dsimp only [Φ₂]
      rw [solowPhi2_def]
      linarith
    calc Δt * |∑ i : Fin s, gfdmLapWeight2D S i * dk i -
          χ * gfdmDx2D S Abar₀ AbarN * ∑ i : Fin s, gfdmWeights2D S i 0 * dk i -
          χ * gfdmDy2D S Abar₀ AbarN * ∑ i : Fin s, gfdmWeights2D S i 1 * dk i|
        ≤ Δt * (Φ₂ * dkMax) := mul_le_mul_of_nonneg_left hinner hΔt.le
      _ = Δt * Φ₂ * dkMax := by ring
  have h3_0 : |(f k₀ + χ * gfdmCenterWeights2D S 0 * gfdmDx2D S k₀ k +
        χ * gfdmCenterWeights2D S 1 * gfdmDy2D S k₀ k +
        χ * gfdmLapCenterWeight2D S * k₀) * (AExact n j - Abar₀)| ≤
      |f k₀ - χ * gfdmCenterWeights2D S 0 ^ 2 * k₀ - χ * gfdmCenterWeights2D S 1 ^ 2 * k₀ +
        χ * gfdmCenterWeights2D S 0 * ∑ i : Fin s, gfdmWeights2D S i 0 * k i +
        χ * gfdmCenterWeights2D S 1 * ∑ i : Fin s, gfdmWeights2D S i 1 * k i +
        χ * gfdmLapCenterWeight2D S * k₀| * dAMax := by
    have hceq : f k₀ + χ * gfdmCenterWeights2D S 0 * gfdmDx2D S k₀ k +
        χ * gfdmCenterWeights2D S 1 * gfdmDy2D S k₀ k + χ * gfdmLapCenterWeight2D S * k₀ =
        f k₀ - χ * gfdmCenterWeights2D S 0 ^ 2 * k₀ - χ * gfdmCenterWeights2D S 1 ^ 2 * k₀ +
        χ * gfdmCenterWeights2D S 0 * ∑ i : Fin s, gfdmWeights2D S i 0 * k i +
        χ * gfdmCenterWeights2D S 1 * ∑ i : Fin s, gfdmWeights2D S i 1 * k i +
        χ * gfdmLapCenterWeight2D S * k₀ := by
      rw [gfdmDx2D_def, gfdmDy2D_def, gfdmPartial2D_def, gfdmPartial2D_def]
      ring
    rw [abs_mul, hceq]
    exact mul_le_mul_of_nonneg_left hA0_bdd (abs_nonneg _)
  have h3_x : |χ * gfdmDx2D S k₀ k * ∑ i : Fin s, gfdmWeights2D S i 0 * dA i| ≤
      (|χ * gfdmCenterWeights2D S 0 * k₀| * ∑ i : Fin s, |gfdmWeights2D S i 0| +
        |χ * ∑ i : Fin s, gfdmWeights2D S i 0 * k i| *
          ∑ i : Fin s, |gfdmWeights2D S i 0|) * dAMax := by
    have hdx_eq : χ * gfdmDx2D S k₀ k =
        -(χ * gfdmCenterWeights2D S 0 * k₀) + χ * ∑ i : Fin s, gfdmWeights2D S i 0 * k i := by
      rw [gfdmDx2D_def, gfdmPartial2D_def]
      ring
    have hdx_le : |χ * gfdmDx2D S k₀ k| ≤
        |χ * gfdmCenterWeights2D S 0 * k₀| + |χ * ∑ i : Fin s, gfdmWeights2D S i 0 * k i| := by
      rw [hdx_eq]
      calc |-(χ * gfdmCenterWeights2D S 0 * k₀) + χ * ∑ i : Fin s, gfdmWeights2D S i 0 * k i|
          ≤ |-(χ * gfdmCenterWeights2D S 0 * k₀)| +
              |χ * ∑ i : Fin s, gfdmWeights2D S i 0 * k i| := abs_add_le _ _
        _ = |χ * gfdmCenterWeights2D S 0 * k₀| +
              |χ * ∑ i : Fin s, gfdmWeights2D S i 0 * k i| := by rw [abs_neg]
    have hsum_le : |∑ i : Fin s, gfdmWeights2D S i 0 * dA i| ≤
        (∑ i : Fin s, |gfdmWeights2D S i 0|) * dAMax :=
      sum_abs_mul_le _ dA dAMax hA_bdd
    rw [abs_mul]
    calc |χ * gfdmDx2D S k₀ k| * |∑ i : Fin s, gfdmWeights2D S i 0 * dA i|
        ≤ (|χ * gfdmCenterWeights2D S 0 * k₀| + |χ * ∑ i : Fin s, gfdmWeights2D S i 0 * k i|) *
            ((∑ i : Fin s, |gfdmWeights2D S i 0|) * dAMax) :=
          mul_le_mul hdx_le hsum_le (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have h3_y : |χ * gfdmDy2D S k₀ k * ∑ i : Fin s, gfdmWeights2D S i 1 * dA i| ≤
      (|χ * gfdmCenterWeights2D S 1 * k₀| * ∑ i : Fin s, |gfdmWeights2D S i 1| +
        |χ * ∑ i : Fin s, gfdmWeights2D S i 1 * k i| *
          ∑ i : Fin s, |gfdmWeights2D S i 1|) * dAMax := by
    have hdy_eq : χ * gfdmDy2D S k₀ k =
        -(χ * gfdmCenterWeights2D S 1 * k₀) + χ * ∑ i : Fin s, gfdmWeights2D S i 1 * k i := by
      rw [gfdmDy2D_def, gfdmPartial2D_def]
      ring
    have hdy_le : |χ * gfdmDy2D S k₀ k| ≤
        |χ * gfdmCenterWeights2D S 1 * k₀| + |χ * ∑ i : Fin s, gfdmWeights2D S i 1 * k i| := by
      rw [hdy_eq]
      calc |-(χ * gfdmCenterWeights2D S 1 * k₀) + χ * ∑ i : Fin s, gfdmWeights2D S i 1 * k i|
          ≤ |-(χ * gfdmCenterWeights2D S 1 * k₀)| +
              |χ * ∑ i : Fin s, gfdmWeights2D S i 1 * k i| := abs_add_le _ _
        _ = |χ * gfdmCenterWeights2D S 1 * k₀| +
              |χ * ∑ i : Fin s, gfdmWeights2D S i 1 * k i| := by rw [abs_neg]
    have hsum_le : |∑ i : Fin s, gfdmWeights2D S i 1 * dA i| ≤
        (∑ i : Fin s, |gfdmWeights2D S i 1|) * dAMax :=
      sum_abs_mul_le _ dA dAMax hA_bdd
    rw [abs_mul]
    calc |χ * gfdmDy2D S k₀ k| * |∑ i : Fin s, gfdmWeights2D S i 1 * dA i|
        ≤ (|χ * gfdmCenterWeights2D S 1 * k₀| + |χ * ∑ i : Fin s, gfdmWeights2D S i 1 * k i|) *
            ((∑ i : Fin s, |gfdmWeights2D S i 1|) * dAMax) :=
          mul_le_mul hdy_le hsum_le (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have h3_lap : |χ * k₀ * ∑ i : Fin s, gfdmLapWeight2D S i * dA i| ≤
      (|χ * k₀| * ∑ i : Fin s, |gfdmLapWeight2D S i|) * dAMax := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (sum_abs_mul_le _ dA dAMax hA_bdd) (abs_nonneg _)
  have h3 : |Δt * ((f k₀ + χ * gfdmCenterWeights2D S 0 * gfdmDx2D S k₀ k +
          χ * gfdmCenterWeights2D S 1 * gfdmDy2D S k₀ k +
          χ * gfdmLapCenterWeight2D S * k₀) * (AExact n j - Abar₀) -
        χ * gfdmDx2D S k₀ k * ∑ i : Fin s, gfdmWeights2D S i 0 * dA i -
        χ * gfdmDy2D S k₀ k * ∑ i : Fin s, gfdmWeights2D S i 1 * dA i -
        χ * k₀ * ∑ i : Fin s, gfdmLapWeight2D S i * dA i)| ≤
      Δt * (Ψ * dAMax) := by
    rw [abs_mul, abs_of_pos hΔt]
    refine mul_le_mul_of_nonneg_left ?_ hΔt.le
    have htriA := abs_sub
      ((f k₀ + χ * gfdmCenterWeights2D S 0 * gfdmDx2D S k₀ k +
          χ * gfdmCenterWeights2D S 1 * gfdmDy2D S k₀ k +
          χ * gfdmLapCenterWeight2D S * k₀) * (AExact n j - Abar₀) -
        χ * gfdmDx2D S k₀ k * ∑ i : Fin s, gfdmWeights2D S i 0 * dA i -
        χ * gfdmDy2D S k₀ k * ∑ i : Fin s, gfdmWeights2D S i 1 * dA i)
      (χ * k₀ * ∑ i : Fin s, gfdmLapWeight2D S i * dA i)
    have htriB := abs_sub
      ((f k₀ + χ * gfdmCenterWeights2D S 0 * gfdmDx2D S k₀ k +
          χ * gfdmCenterWeights2D S 1 * gfdmDy2D S k₀ k +
          χ * gfdmLapCenterWeight2D S * k₀) * (AExact n j - Abar₀) -
        χ * gfdmDx2D S k₀ k * ∑ i : Fin s, gfdmWeights2D S i 0 * dA i)
      (χ * gfdmDy2D S k₀ k * ∑ i : Fin s, gfdmWeights2D S i 1 * dA i)
    have htriC := abs_sub
      ((f k₀ + χ * gfdmCenterWeights2D S 0 * gfdmDx2D S k₀ k +
          χ * gfdmCenterWeights2D S 1 * gfdmDy2D S k₀ k +
          χ * gfdmLapCenterWeight2D S * k₀) * (AExact n j - Abar₀))
      (χ * gfdmDx2D S k₀ k * ∑ i : Fin s, gfdmWeights2D S i 0 * dA i)
    dsimp only [Ψ]
    rw [solowPsi_def]
    linarith
  have h4 : |Δt * rk| ≤ Δt * Rk := by
    rw [abs_mul, abs_of_pos hΔt]
    exact mul_le_mul_of_nonneg_left hrk hΔt.le
  have htri_all1 := abs_add_le
    ((1 - Δt * (gfdmLapCenterWeight2D S + Φ₁)) * (k₀ - kbar n j) +
      Δt * (∑ i : Fin s, gfdmLapWeight2D S i * dk i -
        χ * gfdmDx2D S Abar₀ AbarN * ∑ i : Fin s, gfdmWeights2D S i 0 * dk i -
        χ * gfdmDy2D S Abar₀ AbarN * ∑ i : Fin s, gfdmWeights2D S i 1 * dk i) +
      Δt * ((f k₀ + χ * gfdmCenterWeights2D S 0 * gfdmDx2D S k₀ k +
          χ * gfdmCenterWeights2D S 1 * gfdmDy2D S k₀ k +
          χ * gfdmLapCenterWeight2D S * k₀) * (AExact n j - Abar₀) -
        χ * gfdmDx2D S k₀ k * ∑ i : Fin s, gfdmWeights2D S i 0 * dA i -
        χ * gfdmDy2D S k₀ k * ∑ i : Fin s, gfdmWeights2D S i 1 * dA i -
        χ * k₀ * ∑ i : Fin s, gfdmLapWeight2D S i * dA i))
    (Δt * rk)
  have htri_all2 := abs_add_le
    ((1 - Δt * (gfdmLapCenterWeight2D S + Φ₁)) * (k₀ - kbar n j) +
      Δt * (∑ i : Fin s, gfdmLapWeight2D S i * dk i -
        χ * gfdmDx2D S Abar₀ AbarN * ∑ i : Fin s, gfdmWeights2D S i 0 * dk i -
        χ * gfdmDy2D S Abar₀ AbarN * ∑ i : Fin s, gfdmWeights2D S i 1 * dk i))
    (Δt * ((f k₀ + χ * gfdmCenterWeights2D S 0 * gfdmDx2D S k₀ k +
        χ * gfdmCenterWeights2D S 1 * gfdmDy2D S k₀ k +
        χ * gfdmLapCenterWeight2D S * k₀) * (AExact n j - Abar₀) -
      χ * gfdmDx2D S k₀ k * ∑ i : Fin s, gfdmWeights2D S i 0 * dA i -
      χ * gfdmDy2D S k₀ k * ∑ i : Fin s, gfdmWeights2D S i 1 * dA i -
      χ * k₀ * ∑ i : Fin s, gfdmLapWeight2D S i * dA i))
  have htri_all3 := abs_add_le
    ((1 - Δt * (gfdmLapCenterWeight2D S + Φ₁)) * (k₀ - kbar n j))
    (Δt * (∑ i : Fin s, gfdmLapWeight2D S i * dk i -
      χ * gfdmDx2D S Abar₀ AbarN * ∑ i : Fin s, gfdmWeights2D S i 0 * dk i -
      χ * gfdmDy2D S Abar₀ AbarN * ∑ i : Fin s, gfdmWeights2D S i 1 * dk i))
  linarith

/-- Contraction recurrence bound `E (n + 1) ≤ γ * E n + b` with `0 ≤ γ < 1` and `0 ≤ b` yields
`E m ≤ γ ^ m * E 0 + b / (1 - γ)`. -/
theorem contraction_affine_bound {E : ℕ → ℝ} {γ b : ℝ} {M : ℕ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hb : 0 ≤ b)
    (hstep : ∀ k < M, E (k + 1) ≤ γ * E k + b) (m : ℕ) (hmM : m ≤ M) :
    E m ≤ γ ^ m * E 0 + b / (1 - γ) := by
  have hgron := discrete_gronwall_step_affine_pow (E := E) (a := γ - 1) (b := b) (M := M)
    (by linarith) (fun k hk ↦ by simpa [add_sub_cancel] using hstep k hk) m hmM
  simp only [add_sub_cancel] at hgron
  have hsum_le : ∑ j ∈ Finset.range m, γ ^ j ≤ 1 / (1 - γ) := by
    have hico := geom_sum_Ico_le_of_lt_one hγ0 hγ1 (m := 0) (n := m)
    simpa [Nat.Ico_zero_eq_range] using hico
  have hb_mul : b * ∑ j ∈ Finset.range m, γ ^ j ≤ b / (1 - γ) := by
    calc b * ∑ j ∈ Finset.range m, γ ^ j ≤ b * (1 / (1 - γ)) :=
          mul_le_mul_of_nonneg_left hsum_le hb
      _ = b / (1 - γ) := by ring
  linarith

/-- Quantitative stability-margin contraction bound: for `0 < c`, `0 ≤ 1 - c * Δt`, and
`E (n + 1) ≤ (1 - c * Δt) * E n + Δt * b`, the factor `Δt` cancels in the geometric series
sum, yielding `E m ≤ (1 - c * Δt) ^ m * E 0 + b / c`. -/
theorem contraction_margin_bound {E : ℕ → ℝ} {c Δt b : ℝ} {M : ℕ}
    (hc : 0 < c) (hΔt : 0 < Δt) (hnn : 0 ≤ 1 - c * Δt) (hb : 0 ≤ b)
    (hstep : ∀ k < M, E (k + 1) ≤ (1 - c * Δt) * E k + Δt * b) (m : ℕ) (hmM : m ≤ M) :
    E m ≤ (1 - c * Δt) ^ m * E 0 + b / c := by
  have hlt1 : 1 - c * Δt < 1 := by linarith [mul_pos hc hΔt]
  have hcb := contraction_affine_bound hnn hlt1 (mul_nonneg hΔt.le hb) hstep m hmM
  have hdiv : (Δt * b) / (1 - (1 - c * Δt)) = b / c := by
    have hdenom : 1 - (1 - c * Δt) = c * Δt := by ring
    rw [hdenom]
    field_simp [hc.ne', hΔt.ne']
  rwa [hdiv] at hcb

/-- **Theorem 3.1 — Fixed Contraction Factor Version**:
under  and  uniformly with contraction rate `γ < 1`, both
`maxGridAbs (AExact m - Abar m)` and `maxGridAbs (kExact m - kbar m)` satisfy explicit a priori
error bounds in terms of the initial errors and the local truncation bounds `RA, Rk`. -/
theorem solow_gfdm_convergence {N s : ℕ} [NeZero N] {C : Cloud2D N s} {Δt χ δ : ℝ}
    {f : ℝ → ℝ} {gA : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {kbar Abar kExact AExact : ℕ → Fin N → ℝ} {rA rk : ℕ → Fin N → ℝ}
    {LA RA Rk Ψ T γ : ℝ} {M : ℕ}
    (hkA_num : IsGFDMScheme2D C Δt χ δ 0 f gA kbar Abar)
    (hΔt : 0 < Δt)
    (hexact_A : ∀ n < M, ∀ j : Fin N,
      (AExact (n + 1) j - AExact n j) / Δt =
        AExact n j * gA (C.points j) (AExact n j) + rA n j)
    (hexact_k : ∀ n < M, ∀ j : Fin N,
      (kExact (n + 1) j - kExact n j) / Δt =
        gfdmLap2D (C.star j) (kExact n j) (C.nbrValues (kExact n) j) +
          gfdmFlux2D (C.star j) χ (kExact n j) (C.nbrValues (kExact n) j)
            (AExact n j) (C.nbrValues (AExact n) j) +
          AExact n j * f (kExact n j) - δ * kExact n j + rk n j)
    (hrA : ∀ n < M, ∀ j : Fin N, |rA n j| ≤ RA)
    (hrk : ∀ n < M, ∀ j : Fin N, |rk n j| ≤ Rk)
    (hg_diff : ∀ n < M, ∀ j : Fin N, ∀ x ∈ Set.uIcc (AExact n j) (Abar n j),
      DifferentiableAt ℝ (gA (C.points j)) x)
    (hLA : ∀ n < M, ∀ j : Fin N, ∀ x ∈ Set.uIcc (AExact n j) (Abar n j),
      |gA (C.points j) x + x * deriv (gA (C.points j)) x| ≤ LA)
    (hLA_nn : 0 ≤ LA) (hRA_nn : 0 ≤ RA) (hRk_nn : 0 ≤ Rk)
    (hf_diff : ∀ n < M, ∀ j : Fin N,
      ContinuousOn f (Set.uIcc (kExact n j) (kbar n j)) ∧
      DifferentiableOn ℝ f (Set.Ioo (min (kExact n j) (kbar n j))
        (max (kExact n j) (kbar n j))))
    (hΨ : ∀ n < M, ∀ j : Fin N,
      solowPsi (C.star j) χ f (kExact n j) (C.nbrValues (kExact n) j) ≤ Ψ)
    (hΨ_nn : 0 ≤ Ψ)
    (h_stab : ∀ n < M, ∀ j : Fin N, ∀ ξ ∈ Set.uIcc (kExact n j) (kbar n j),
      |1 - Δt * (gfdmLapCenterWeight2D (C.star j) +
          solowPhi1 (C.star j) χ δ (deriv f ξ) (Abar n j) (C.nbrValues (Abar n) j))| +
        Δt * solowPhi2 (C.star j) χ (Abar n j) (C.nbrValues (Abar n) j) ≤ γ)
    (hγ_lt : γ < 1)
    {m : ℕ} (hmM : m ≤ M) (hmT : (m : ℝ) * Δt ≤ T) :
    let E_A0 := maxGridAbs (fun j ↦ AExact 0 j - Abar 0 j)
    let E_k0 := maxGridAbs (fun j ↦ kExact 0 j - kbar 0 j)
    let A_bound := Real.exp (T * LA) * (E_A0 + T * RA)
    maxGridAbs (fun j ↦ AExact m j - Abar m j) ≤ A_bound ∧
      maxGridAbs (fun j ↦ kExact m j - kbar m j) ≤
        γ ^ m * E_k0 + (Δt * (Ψ * A_bound + Rk)) / (1 - γ) := by
  intro E_A0 E_k0 A_bound
  have hAm_le : ∀ n ≤ M, (n : ℝ) * Δt ≤ T →
      maxGridAbs (fun j ↦ AExact n j - Abar n j) ≤ A_bound := fun n hnM hnT ↦
    error_A_global_le hkA_num hΔt hexact_A hrA hg_diff hLA hLA_nn hRA_nn hnM hnT
  have hAm := hAm_le m hmM hmT
  refine ⟨hAm, ?_⟩
  let Ek : ℕ → ℝ := fun n ↦ maxGridAbs (fun j ↦ kExact n j - kbar n j)
  have hk_step : ∀ n < m, Ek (n + 1) ≤ γ * Ek n + Δt * (Ψ * A_bound + Rk) := by
    intro n hnm
    have hnM : n < M := lt_of_lt_of_le hnm hmM
    have hnT : (n : ℝ) * Δt ≤ T := by
      have hcast : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hnm.le
      exact (mul_le_mul_of_nonneg_right hcast hΔt.le).trans hmT
    have hAn_le : maxGridAbs (fun j ↦ AExact n j - Abar n j) ≤ A_bound := hAm_le n hnM.le hnT
    dsimp only [Ek]
    rw [maxGridAbs_le_iff]
    intro j
    obtain ⟨ξ, hξ_mem, hmv⟩ := exists_deriv_mul_sub_eq_sub (hf_diff n hnM j).1
      (hf_diff n hnM j).2
    have hpt := error_k_one_step_le hkA_num hΔt (hexact_k n hnM j) (hrk n hnM j) hmv
    have hstab_nj := h_stab n hnM j ξ hξ_mem
    have hEk_nn : 0 ≤ maxGridAbs (fun i ↦ kExact n i - kbar n i) := maxGridAbs_nonneg _
    have hAn_nn : 0 ≤ maxGridAbs (fun i ↦ AExact n i - Abar n i) := maxGridAbs_nonneg _
    have hΨ_nj := hΨ n hnM j
    have h1 : (|1 - Δt * (gfdmLapCenterWeight2D (C.star j) +
            solowPhi1 (C.star j) χ δ (deriv f ξ) (Abar n j) (C.nbrValues (Abar n) j))| +
          Δt * solowPhi2 (C.star j) χ (Abar n j) (C.nbrValues (Abar n) j)) *
          maxGridAbs (fun i ↦ kExact n i - kbar n i) ≤
        γ * maxGridAbs (fun i ↦ kExact n i - kbar n i) :=
      mul_le_mul_of_nonneg_right hstab_nj hEk_nn
    have h2 : solowPsi (C.star j) χ f (kExact n j) (C.nbrValues (kExact n) j) *
          maxGridAbs (fun i ↦ AExact n i - Abar n i) ≤ Ψ * A_bound :=
      mul_le_mul hΨ_nj hAn_le hAn_nn hΨ_nn
    have h3 : Δt * (solowPsi (C.star j) χ f (kExact n j) (C.nbrValues (kExact n) j) *
          maxGridAbs (fun i ↦ AExact n i - Abar n i) + Rk) ≤
        Δt * (Ψ * A_bound + Rk) :=
      mul_le_mul_of_nonneg_left (by linarith) hΔt.le
    linarith
  have hT_nn : 0 ≤ T := (mul_nonneg (Nat.cast_nonneg m) hΔt.le).trans hmT
  have hA_nn : 0 ≤ A_bound :=
    mul_nonneg (Real.exp_pos _).le (add_nonneg (maxGridAbs_nonneg _) (mul_nonneg hT_nn hRA_nn))
  have hb_nn : 0 ≤ Δt * (Ψ * A_bound + Rk) :=
    mul_nonneg hΔt.le (add_nonneg (mul_nonneg hΨ_nn hA_nn) hRk_nn)
  by_cases hm0 : m = 0
  · subst hm0
    simp only [pow_zero, one_mul, E_k0]
    have hpos : 0 ≤ (Δt * (Ψ * A_bound + Rk)) / (1 - γ) :=
      div_nonneg hb_nn (sub_pos.mpr hγ_lt).le
    linarith
  · have hγ_nn : 0 ≤ γ := by
      have hM_pos : 0 < M := lt_of_lt_of_le (Nat.pos_of_ne_zero hm0) hmM
      obtain ⟨ξ, hξ_mem, _⟩ := exists_deriv_mul_sub_eq_sub (hf_diff 0 hM_pos 0).1
        (hf_diff 0 hM_pos 0).2
      have hstab0 := h_stab 0 hM_pos 0 ξ hξ_mem
      have hΦ2_nn := solowPhi2_nonneg (C.star 0) χ (Abar 0 0) (C.nbrValues (Abar 0) 0)
      have hpos : 0 ≤ |1 - Δt * (gfdmLapCenterWeight2D (C.star 0) +
          solowPhi1 (C.star 0) χ δ (deriv f ξ) (Abar 0 0) (C.nbrValues (Abar 0) 0))| +
          Δt * solowPhi2 (C.star 0) χ (Abar 0 0) (C.nbrValues (Abar 0) 0) :=
        add_nonneg (abs_nonneg _) (mul_nonneg hΔt.le hΦ2_nn)
      exact hpos.trans hstab0
    exact contraction_affine_bound hγ_nn hγ_lt hb_nn hk_step m le_rfl

/-- **Theorem 3.1 — Uniform Stability Margin Version**:
under  and  with uniform margin `c > 0`, the `Δt` factor cancels
in the geometric series sum, yielding a `Δt`-uniform bound `(Ψ * A_bound + Rk) / c`. -/
theorem solow_gfdm_convergence_margin {N s : ℕ} [NeZero N] {C : Cloud2D N s} {Δt χ δ : ℝ}
    {f : ℝ → ℝ} {gA : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {kbar Abar kExact AExact : ℕ → Fin N → ℝ} {rA rk : ℕ → Fin N → ℝ}
    {LA RA Rk Ψ T c : ℝ} {M : ℕ}
    (hkA_num : IsGFDMScheme2D C Δt χ δ 0 f gA kbar Abar)
    (hΔt : 0 < Δt)
    (hexact_A : ∀ n < M, ∀ j : Fin N,
      (AExact (n + 1) j - AExact n j) / Δt =
        AExact n j * gA (C.points j) (AExact n j) + rA n j)
    (hexact_k : ∀ n < M, ∀ j : Fin N,
      (kExact (n + 1) j - kExact n j) / Δt =
        gfdmLap2D (C.star j) (kExact n j) (C.nbrValues (kExact n) j) +
          gfdmFlux2D (C.star j) χ (kExact n j) (C.nbrValues (kExact n) j)
            (AExact n j) (C.nbrValues (AExact n) j) +
          AExact n j * f (kExact n j) - δ * kExact n j + rk n j)
    (hrA : ∀ n < M, ∀ j : Fin N, |rA n j| ≤ RA)
    (hrk : ∀ n < M, ∀ j : Fin N, |rk n j| ≤ Rk)
    (hg_diff : ∀ n < M, ∀ j : Fin N, ∀ x ∈ Set.uIcc (AExact n j) (Abar n j),
      DifferentiableAt ℝ (gA (C.points j)) x)
    (hLA : ∀ n < M, ∀ j : Fin N, ∀ x ∈ Set.uIcc (AExact n j) (Abar n j),
      |gA (C.points j) x + x * deriv (gA (C.points j)) x| ≤ LA)
    (hLA_nn : 0 ≤ LA) (hRA_nn : 0 ≤ RA) (hRk_nn : 0 ≤ Rk)
    (hf_diff : ∀ n < M, ∀ j : Fin N,
      ContinuousOn f (Set.uIcc (kExact n j) (kbar n j)) ∧
      DifferentiableOn ℝ f (Set.Ioo (min (kExact n j) (kbar n j))
        (max (kExact n j) (kbar n j))))
    (hΨ : ∀ n < M, ∀ j : Fin N,
      solowPsi (C.star j) χ f (kExact n j) (C.nbrValues (kExact n) j) ≤ Ψ)
    (hΨ_nn : 0 ≤ Ψ) (hc_pos : 0 < c)
    (h_hip1 : ∀ n < M, ∀ j : Fin N, ∀ ξ ∈ Set.uIcc (kExact n j) (kbar n j),
      c ≤ gfdmLapCenterWeight2D (C.star j) +
        solowPhi1 (C.star j) χ δ (deriv f ξ) (Abar n j) (C.nbrValues (Abar n) j) -
        solowPhi2 (C.star j) χ (Abar n j) (C.nbrValues (Abar n) j))
    (h_hip2 : ∀ n < M, ∀ j : Fin N, ∀ ξ ∈ Set.uIcc (kExact n j) (kbar n j),
      Δt * (gfdmLapCenterWeight2D (C.star j) +
        solowPhi1 (C.star j) χ δ (deriv f ξ) (Abar n j) (C.nbrValues (Abar n) j) +
        solowPhi2 (C.star j) χ (Abar n j) (C.nbrValues (Abar n) j) + c) ≤ 2)
    {m : ℕ} (hmM : m ≤ M) (hmT : (m : ℝ) * Δt ≤ T) :
    let E_A0 := maxGridAbs (fun j ↦ AExact 0 j - Abar 0 j)
    let E_k0 := maxGridAbs (fun j ↦ kExact 0 j - kbar 0 j)
    let A_bound := Real.exp (T * LA) * (E_A0 + T * RA)
    maxGridAbs (fun j ↦ AExact m j - Abar m j) ≤ A_bound ∧
      maxGridAbs (fun j ↦ kExact m j - kbar m j) ≤
        (1 - c * Δt) ^ m * E_k0 + (Ψ * A_bound + Rk) / c := by
  intro E_A0 E_k0 A_bound
  have hAm_le : ∀ n ≤ M, (n : ℝ) * Δt ≤ T →
      maxGridAbs (fun j ↦ AExact n j - Abar n j) ≤ A_bound := fun n hnM hnT ↦
    error_A_global_le hkA_num hΔt hexact_A hrA hg_diff hLA hLA_nn hRA_nn hnM hnT
  have hAm := hAm_le m hmM hmT
  refine ⟨hAm, ?_⟩
  have hT_nn : 0 ≤ T := (mul_nonneg (Nat.cast_nonneg m) hΔt.le).trans hmT
  have hA_nn : 0 ≤ A_bound :=
    mul_nonneg (Real.exp_pos _).le (add_nonneg (maxGridAbs_nonneg _) (mul_nonneg hT_nn hRA_nn))
  have hb_nn : 0 ≤ Ψ * A_bound + Rk := add_nonneg (mul_nonneg hΨ_nn hA_nn) hRk_nn
  by_cases hm0 : m = 0
  · subst hm0
    simp only [pow_zero, one_mul, E_k0]
    have hpos : 0 ≤ (Ψ * A_bound + Rk) / c := div_nonneg hb_nn hc_pos.le
    linarith
  · have hM_pos : 0 < M := lt_of_lt_of_le (Nat.pos_of_ne_zero hm0) hmM
    obtain ⟨ξ₀, hξ₀_mem, _⟩ := exists_deriv_mul_sub_eq_sub (hf_diff 0 hM_pos 0).1
      (hf_diff 0 hM_pos 0).2
    have hnn : 0 ≤ 1 - c * Δt :=
      one_sub_margin_mul_nonneg hΔt.le
        (solowPhi2_nonneg (C.star 0) χ (Abar 0 0) (C.nbrValues (Abar 0) 0))
        (h_hip1 0 hM_pos 0 ξ₀ hξ₀_mem) (h_hip2 0 hM_pos 0 ξ₀ hξ₀_mem)
    let Ek : ℕ → ℝ := fun n ↦ maxGridAbs (fun j ↦ kExact n j - kbar n j)
    have hk_step : ∀ n < m, Ek (n + 1) ≤ (1 - c * Δt) * Ek n + Δt * (Ψ * A_bound + Rk) := by
      intro n hnm
      have hnM : n < M := lt_of_lt_of_le hnm hmM
      have hnT : (n : ℝ) * Δt ≤ T := by
        have hcast : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hnm.le
        exact (mul_le_mul_of_nonneg_right hcast hΔt.le).trans hmT
      have hAn_le : maxGridAbs (fun j ↦ AExact n j - Abar n j) ≤ A_bound := hAm_le n hnM.le hnT
      dsimp only [Ek]
      rw [maxGridAbs_le_iff]
      intro j
      obtain ⟨ξ, hξ_mem, hmv⟩ := exists_deriv_mul_sub_eq_sub (hf_diff n hnM j).1
        (hf_diff n hnM j).2
      have hpt := error_k_one_step_le hkA_num hΔt (hexact_k n hnM j) (hrk n hnM j) hmv
      have hmargin := abs_one_sub_add_le_one_sub_of_margin hΔt.le
        (h_hip1 n hnM j ξ hξ_mem) (h_hip2 n hnM j ξ hξ_mem)
      have hEk_nn : 0 ≤ maxGridAbs (fun i ↦ kExact n i - kbar n i) := maxGridAbs_nonneg _
      have hAn_nn : 0 ≤ maxGridAbs (fun i ↦ AExact n i - Abar n i) := maxGridAbs_nonneg _
      have h1 : (|1 - Δt * (gfdmLapCenterWeight2D (C.star j) +
              solowPhi1 (C.star j) χ δ (deriv f ξ) (Abar n j) (C.nbrValues (Abar n) j))| +
            Δt * solowPhi2 (C.star j) χ (Abar n j) (C.nbrValues (Abar n) j)) *
            maxGridAbs (fun i ↦ kExact n i - kbar n i) ≤
          (1 - c * Δt) * maxGridAbs (fun i ↦ kExact n i - kbar n i) :=
        mul_le_mul_of_nonneg_right hmargin hEk_nn
      have h2 : solowPsi (C.star j) χ f (kExact n j) (C.nbrValues (kExact n) j) *
            maxGridAbs (fun i ↦ AExact n i - Abar n i) ≤ Ψ * A_bound :=
        mul_le_mul (hΨ n hnM j) hAn_le hAn_nn hΨ_nn
      have h3 : Δt * (solowPsi (C.star j) χ f (kExact n j) (C.nbrValues (kExact n) j) *
            maxGridAbs (fun i ↦ AExact n i - Abar n i) + Rk) ≤
          Δt * (Ψ * A_bound + Rk) :=
        mul_le_mul_of_nonneg_left (by linarith) hΔt.le
      linarith
    exact contraction_margin_bound hc_pos hΔt hnn hb_nn hk_step m le_rfl

/-- **Theorem 3.1 — Asymptotic Convergence**:
as the initial discretization errors and local truncation bounds `(RA ι, Rk ι)` vanish along a
filter `F` under uniform stability margin `c > 0`, both discrete `ℓ^∞` errors converge to `0`. -/
theorem solow_gfdm_tendsto {ι : Type*} {F : Filter ι}
    {N s : ι → ℕ} [∀ i, NeZero (N i)] {C : ∀ i, Cloud2D (N i) (s i)}
    {Δt : ι → ℝ} {χ δ : ℝ} {f : ℝ → ℝ} {gA : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {kbar Abar kExact AExact : ∀ i, ℕ → Fin (N i) → ℝ}
    {rA rk : ∀ i, ℕ → Fin (N i) → ℝ}
    {LA Ψ T c : ℝ} {RA Rk : ι → ℝ} {M m : ι → ℕ}
    (hkA_num : ∀ i, IsGFDMScheme2D (C i) (Δt i) χ δ 0 f gA (kbar i) (Abar i))
    (hΔt : ∀ i, 0 < Δt i)
    (hexact_A : ∀ i, ∀ n < M i, ∀ j : Fin (N i),
      (AExact i (n + 1) j - AExact i n j) / Δt i =
        AExact i n j * gA ((C i).points j) (AExact i n j) + rA i n j)
    (hexact_k : ∀ i, ∀ n < M i, ∀ j : Fin (N i),
      (kExact i (n + 1) j - kExact i n j) / Δt i =
        gfdmLap2D ((C i).star j) (kExact i n j) ((C i).nbrValues (kExact i n) j) +
          gfdmFlux2D ((C i).star j) χ (kExact i n j) ((C i).nbrValues (kExact i n) j)
            (AExact i n j) ((C i).nbrValues (AExact i n) j) +
          AExact i n j * f (kExact i n j) - δ * kExact i n j + rk i n j)
    (hrA : ∀ i, ∀ n < M i, ∀ j : Fin (N i), |rA i n j| ≤ RA i)
    (hrk : ∀ i, ∀ n < M i, ∀ j : Fin (N i), |rk i n j| ≤ Rk i)
    (hg_diff : ∀ i, ∀ n < M i, ∀ j : Fin (N i), ∀ x ∈ Set.uIcc (AExact i n j) (Abar i n j),
      DifferentiableAt ℝ (gA ((C i).points j)) x)
    (hLA : ∀ i, ∀ n < M i, ∀ j : Fin (N i), ∀ x ∈ Set.uIcc (AExact i n j) (Abar i n j),
      |gA ((C i).points j) x + x * deriv (gA ((C i).points j)) x| ≤ LA)
    (hLA_nn : 0 ≤ LA) (hRA_nn : ∀ i, 0 ≤ RA i) (hRk_nn : ∀ i, 0 ≤ Rk i)
    (hf_diff : ∀ i, ∀ n < M i, ∀ j : Fin (N i),
      ContinuousOn f (Set.uIcc (kExact i n j) (kbar i n j)) ∧
      DifferentiableOn ℝ f (Set.Ioo (min (kExact i n j) (kbar i n j))
        (max (kExact i n j) (kbar i n j))))
    (hΨ : ∀ i, ∀ n < M i, ∀ j : Fin (N i),
      solowPsi ((C i).star j) χ f (kExact i n j) ((C i).nbrValues (kExact i n) j) ≤ Ψ)
    (hΨ_nn : 0 ≤ Ψ) (hc_pos : 0 < c)
    (h_hip1 : ∀ i, ∀ n < M i, ∀ j : Fin (N i), ∀ ξ ∈ Set.uIcc (kExact i n j) (kbar i n j),
      c ≤ gfdmLapCenterWeight2D ((C i).star j) +
        solowPhi1 ((C i).star j) χ δ (deriv f ξ) (Abar i n j) ((C i).nbrValues (Abar i n) j) -
        solowPhi2 ((C i).star j) χ (Abar i n j) ((C i).nbrValues (Abar i n) j))
    (h_hip2 : ∀ i, ∀ n < M i, ∀ j : Fin (N i), ∀ ξ ∈ Set.uIcc (kExact i n j) (kbar i n j),
      Δt i * (gfdmLapCenterWeight2D ((C i).star j) +
        solowPhi1 ((C i).star j) χ δ (deriv f ξ) (Abar i n j) ((C i).nbrValues (Abar i n) j) +
        solowPhi2 ((C i).star j) χ (Abar i n j) ((C i).nbrValues (Abar i n) j) + c) ≤ 2)
    (hmM : ∀ i, m i ≤ M i) (hmT : ∀ i, (m i : ℝ) * Δt i ≤ T)
    (hEA0_lim : Tendsto (fun i ↦ maxGridAbs (fun j ↦ AExact i 0 j - Abar i 0 j)) F (𝓝 0))
    (hEk0_lim : Tendsto (fun i ↦ maxGridAbs (fun j ↦ kExact i 0 j - kbar i 0 j)) F (𝓝 0))
    (hRA_lim : Tendsto RA F (𝓝 0))
    (hRk_lim : Tendsto Rk F (𝓝 0)) :
    Tendsto (fun i ↦ maxGridAbs (fun j ↦ AExact i (m i) j - Abar i (m i) j)) F (𝓝 0) ∧
      Tendsto (fun i ↦ maxGridAbs (fun j ↦ kExact i (m i) j - kbar i (m i) j)) F (𝓝 0) := by
  let A_bound : ι → ℝ := fun i ↦
    Real.exp (T * LA) * (maxGridAbs (fun j ↦ AExact i 0 j - Abar i 0 j) + T * RA i)
  have hA_bound_lim : Tendsto A_bound F (𝓝 0) := by
    have h0 : Tendsto
        (fun i ↦ Real.exp (T * LA) *
          (maxGridAbs (fun j ↦ AExact i 0 j - Abar i 0 j) + T * RA i))
        F (𝓝 (Real.exp (T * LA) * (0 + T * 0))) :=
      tendsto_const_nhds.mul (hEA0_lim.add (tendsto_const_nhds.mul hRA_lim))
    simpa [A_bound] using h0
  have hconv : ∀ i,
      maxGridAbs (fun j ↦ AExact i (m i) j - Abar i (m i) j) ≤ A_bound i ∧
      maxGridAbs (fun j ↦ kExact i (m i) j - kbar i (m i) j) ≤
        maxGridAbs (fun j ↦ kExact i 0 j - kbar i 0 j) + (Ψ * A_bound i + Rk i) / c := by
    intro i
    have hstep := solow_gfdm_convergence_margin (hkA_num i) (hΔt i) (hexact_A i) (hexact_k i)
      (hrA i) (hrk i) (hg_diff i) (hLA i) hLA_nn (hRA_nn i) (hRk_nn i) (hf_diff i) (hΨ i)
      hΨ_nn hc_pos (h_hip1 i) (h_hip2 i) (hmM i) (hmT i)
    dsimp only at hstep
    refine ⟨hstep.1, ?_⟩
    have hpow_le : (1 - c * Δt i) ^ m i ≤ 1 := by
      by_cases hm0 : m i = 0
      · rw [hm0, pow_zero]
      · have hM_pos : 0 < M i := lt_of_lt_of_le (Nat.pos_of_ne_zero hm0) (hmM i)
        obtain ⟨ξ₀, hξ₀_mem, _⟩ := exists_deriv_mul_sub_eq_sub (hf_diff i 0 hM_pos 0).1
          (hf_diff i 0 hM_pos 0).2
        have hnn : 0 ≤ 1 - c * Δt i :=
          one_sub_margin_mul_nonneg (hΔt i).le
            (solowPhi2_nonneg ((C i).star 0) χ (Abar i 0 0) ((C i).nbrValues (Abar i 0) 0))
            (h_hip1 i 0 hM_pos 0 ξ₀ hξ₀_mem) (h_hip2 i 0 hM_pos 0 ξ₀ hξ₀_mem)
        have hle1 : 1 - c * Δt i ≤ 1 := by linarith [mul_pos hc_pos (hΔt i)]
        exact pow_le_one₀ hnn hle1
    have hEk0_mul : (1 - c * Δt i) ^ m i * maxGridAbs (fun j ↦ kExact i 0 j - kbar i 0 j) ≤
        maxGridAbs (fun j ↦ kExact i 0 j - kbar i 0 j) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hpow_le (maxGridAbs_nonneg _)
    linarith [hstep.2]
  have hk_bound_lim : Tendsto
      (fun i ↦ maxGridAbs (fun j ↦ kExact i 0 j - kbar i 0 j) + (Ψ * A_bound i + Rk i) / c)
      F (𝓝 0) := by
    have h0 : Tendsto
        (fun i ↦ maxGridAbs (fun j ↦ kExact i 0 j - kbar i 0 j) + (Ψ * A_bound i + Rk i) / c)
        F (𝓝 (0 + (Ψ * 0 + 0) / c)) :=
      hEk0_lim.add (((tendsto_const_nhds.mul hA_bound_lim).add hRk_lim).div_const c)
    simpa using h0
  constructor
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hA_bound_lim
      (Eventually.of_forall fun i ↦ maxGridAbs_nonneg _)
      (Eventually.of_forall fun i ↦ (hconv i).1)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hk_bound_lim
      (Eventually.of_forall fun i ↦ maxGridAbs_nonneg _)
      (Eventually.of_forall fun i ↦ (hconv i).2)

end CapitalConvergence

end

end Papers.arxiv_2402_02197
