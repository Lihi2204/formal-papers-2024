module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andras Balogh, Tamer Oraby, "Stochastic
   games of parental vaccination decision making and bounded rationality", arXiv:2411.05369,
   https://arxiv.org/abs/2411.05369v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_05369.Defs

import PaperLib.Probability.Martingale.ContinuousStrongLaw
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Endemic Equilibrium `L²` Time-Average Fluctuation Bounds (`arXiv:2411.05369`)

This module formalizes the Lyapunov-based `L²` time-average fluctuation theorem around an interior
endemic partial-vaccination equilibrium `E₅ = (Sₑ, Iₑ, xₑ)` from Balogh and Oraby
(`arXiv:2411.05369`, `main_2.tex`, Section 3.1.1, lines 659–715), together with its zero
disease-transmission noise specialization (`σ₁ = 0`):

1. **Interior endemic equilibria and Lyapunov functional**:
   `IsInteriorEndemicEquilibrium`, `lyapunovV₁`, `lyapunovV₂`, `lyapunovV₃`, and `lyapunovV`,
   together with Gibbs/log nonnegativity (`lyapunovV₁_nonneg`, `lyapunovV₂_nonneg`,
   `lyapunovV₃_nonneg`, `lyapunovV_nonneg`) and verification that `equilibriumE₅ p` is an
   interior endemic equilibrium whenever `1 < p.R₀`, `(p.δ, p.ω) ∈ region5₁ p ∪ region5₂ p`, and
   `p.δ < (1 / 4) * p.κ * p.sigmaSq` (`isInteriorEndemicEquilibrium_equilibriumE₅`).
2. **Componentwise Itô differentials and drift cancellation**:
   applying the one-dimensional `C²` Itô formula (`IsItoProcess.comp_contDiffOn_indist` on `(0, 1)`
   for `V₁(x)`, `IsItoProcess.comp_contDiff_indist` on `ℝ` for `V₂(S + I)`, and
   `IsItoProcess.comp_contDiffOn_indist` on `(0, ∞)` for `V₃(I)`), establishing exact cancellation
   of the cross-terms `μ(x - xₑ)(I - Iₑ)` and `(2μ + γ)(I - Iₑ)(S - Sₑ)` and the quadratic
   upper bound on the generator `LV`.
3. **Asymptotic `L²` time-average fluctuation bounds**:
   applying the strong law of large numbers for bounded-integrand local Brownian Itô integrals
   (`ProbabilityTheory.ae_tendsto_localItoIntegral_div_id_zero_of_bdd`) to obtain the general
   `E₅`-type bound (`thm_endemic_fluctuation`), its specialization to `equilibriumE₅ p`
   (`thm_endemic_fluctuation_equilibriumE₅`), and the `σ₁ = 0` corollary
   (`thm_endemic_fluctuation_sigma1_zero`).

## Main declarations

* `Papers.arxiv_2411_05369.IsInteriorEndemicEquilibrium`,
  `Papers.arxiv_2411_05369.isInteriorEndemicEquilibrium_iff`,
  `Papers.arxiv_2411_05369.isInteriorEndemicEquilibrium_equilibriumE₅`: interior endemic
  equilibrium characterization and existence at `equilibriumE₅ p`.
* `Papers.arxiv_2411_05369.lyapunovV₁`, `Papers.arxiv_2411_05369.lyapunovV₂`,
  `Papers.arxiv_2411_05369.lyapunovV₃`, `Papers.arxiv_2411_05369.lyapunovV`,
  `Papers.arxiv_2411_05369.lyapunovV_nonneg`: composite Lyapunov function and nonnegativity.
* `Papers.arxiv_2411_05369.thm_endemic_fluctuation`,
  `Papers.arxiv_2411_05369.thm_endemic_fluctuation_equilibriumE₅`,
  `Papers.arxiv_2411_05369.thm_endemic_fluctuation_sigma1_zero`: main `L²` time-average
  fluctuation theorems (`main_2.tex:659-715`).

## Source correspondence

* `main_2.tex` (`arXiv:2411.05369`, Section 3.1.1):
  * Unnamed Theorem (`main_2.tex:659-708`): `lyapunovV₁`, `lyapunovV₂`, `lyapunovV₃`, `lyapunovV`,
    `thm_endemic_fluctuation`, `thm_endemic_fluctuation_equilibriumE₅`.
  * Corollary for `σ₁² = 0` (`main_2.tex:710-715`): `thm_endemic_fluctuation_sigma1_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology intervalIntegral
open TauCeti TauCeti.Probability
open scoped NNReal ENNReal

namespace Papers.arxiv_2411_05369

/-! ### 1. Interior Endemic Equilibria and Lyapunov Functional -/

section Definitions

/-- An interior endemic equilibrium `(Sₑ, Iₑ, xₑ)` of `\eqref{SIR}` (`E₅` type with `xₑ ≠ 0, 1`
and `Iₑ > 0`). -/
@[expose] def IsInteriorEndemicEquilibrium (p : ModelParams) (Sₑ Iₑ xₑ : ℝ) : Prop :=
  0 < Iₑ ∧ xₑ ∈ Set.Ioo (0 : ℝ) 1 ∧
    p.sirDriftS Sₑ Iₑ xₑ = 0 ∧ p.sirDriftI Sₑ Iₑ xₑ = 0 ∧ p.sirDriftX Sₑ Iₑ xₑ = 0

lemma isInteriorEndemicEquilibrium_iff (p : ModelParams) (Sₑ Iₑ xₑ : ℝ) :
    IsInteriorEndemicEquilibrium p Sₑ Iₑ xₑ ↔
      0 < Iₑ ∧ xₑ ∈ Set.Ioo (0 : ℝ) 1 ∧
        p.sirDriftS Sₑ Iₑ xₑ = 0 ∧ p.sirDriftI Sₑ Iₑ xₑ = 0 ∧ p.sirDriftX Sₑ Iₑ xₑ = 0 :=
  Iff.rfl

/-- Relative-entropy Lyapunov component
`V₁(x) = -xₑ log(x / xₑ) - (1 - xₑ) log((1 - x) / (1 - xₑ))` (`main_2.tex:671`). -/
@[expose] def lyapunovV₁ (xₑ x : ℝ) : ℝ :=
  -xₑ * Real.log (x / xₑ) - (1 - xₑ) * Real.log ((1 - x) / (1 - xₑ))

lemma lyapunovV₁_def (xₑ x : ℝ) :
    lyapunovV₁ xₑ x = -xₑ * Real.log (x / xₑ) - (1 - xₑ) * Real.log ((1 - x) / (1 - xₑ)) := rfl

/-- Quadratic total-nonrecovered Lyapunov component `V₂(S, I) = (1 / 2) ((S - Sₑ) + (I - Iₑ))²`
(`main_2.tex:672`). -/
@[expose] def lyapunovV₂ (Sₑ Iₑ S I : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (S - Sₑ + I - Iₑ) ^ 2

lemma lyapunovV₂_def (Sₑ Iₑ S I : ℝ) :
    lyapunovV₂ Sₑ Iₑ S I = (1 / 2 : ℝ) * (S - Sₑ + I - Iₑ) ^ 2 := rfl

/-- Logarithmic infected-compartment Lyapunov component `V₃(I) = I - Iₑ - Iₑ log(I / Iₑ)`
(`main_2.tex:673`). -/
@[expose] def lyapunovV₃ (Iₑ I : ℝ) : ℝ :=
  I - Iₑ - Iₑ * Real.log (I / Iₑ)

lemma lyapunovV₃_def (Iₑ I : ℝ) :
    lyapunovV₃ Iₑ I = I - Iₑ - Iₑ * Real.log (I / Iₑ) := rfl

/-- Composite Lyapunov function
`V(S, I, x) = (μ / κ) V₁(x) + V₂(S, I) + ((2μ + γ) / β) V₃(I)` (`main_2.tex:691`). -/
@[expose] def lyapunovV (p : ModelParams) (Sₑ Iₑ xₑ S I x : ℝ) : ℝ :=
  (p.μ / p.κ) * lyapunovV₁ xₑ x + lyapunovV₂ Sₑ Iₑ S I +
    ((2 * p.μ + p.γ) / p.β) * lyapunovV₃ Iₑ I

lemma lyapunovV_def (p : ModelParams) (Sₑ Iₑ xₑ S I x : ℝ) :
    lyapunovV p Sₑ Iₑ xₑ S I x =
      (p.μ / p.κ) * lyapunovV₁ xₑ x + lyapunovV₂ Sₑ Iₑ S I +
        ((2 * p.μ + p.γ) / p.β) * lyapunovV₃ Iₑ I := rfl

/-- Nonnegativity of `V₁(x)` for `xₑ, x ∈ (0, 1)` by the logarithmic inequality
`log u ≤ u - 1`. -/
theorem lyapunovV₁_nonneg {xₑ x : ℝ} (hxₑ : xₑ ∈ Set.Ioo (0 : ℝ) 1) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ lyapunovV₁ xₑ x := by
  have hxₑ1 : 0 < 1 - xₑ := sub_pos.mpr hxₑ.2
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hu₁ : 0 < x / xₑ := div_pos hx.1 hxₑ.1
  have hu₂ : 0 < (1 - x) / (1 - xₑ) := div_pos hx1 hxₑ1
  have hlog₁ : Real.log (x / xₑ) ≤ x / xₑ - 1 := Real.log_le_sub_one_of_pos hu₁
  have hlog₂ : Real.log ((1 - x) / (1 - xₑ)) ≤ (1 - x) / (1 - xₑ) - 1 :=
    Real.log_le_sub_one_of_pos hu₂
  have hmul₁ : 0 ≤ xₑ * (x / xₑ - 1 - Real.log (x / xₑ)) :=
    mul_nonneg hxₑ.1.le (by linarith)
  have hmul₂ : 0 ≤ (1 - xₑ) * ((1 - x) / (1 - xₑ) - 1 - Real.log ((1 - x) / (1 - xₑ))) :=
    mul_nonneg hxₑ1.le (by linarith)
  have hid : lyapunovV₁ xₑ x =
      xₑ * (x / xₑ - 1 - Real.log (x / xₑ)) +
        (1 - xₑ) * ((1 - x) / (1 - xₑ) - 1 - Real.log ((1 - x) / (1 - xₑ))) := by
    rw [lyapunovV₁_def]
    have hc₁ : xₑ * (x / xₑ) = x := mul_div_cancel₀ x hxₑ.1.ne'
    have hc₂ : (1 - xₑ) * ((1 - x) / (1 - xₑ)) = 1 - x := mul_div_cancel₀ (1 - x) hxₑ1.ne'
    linarith
  linarith

/-- Nonnegativity of `V₂(S, I)`. -/
theorem lyapunovV₂_nonneg (Sₑ Iₑ S I : ℝ) : 0 ≤ lyapunovV₂ Sₑ Iₑ S I := by
  rw [lyapunovV₂_def]; positivity

/-- Nonnegativity of `V₃(I)` for `Iₑ, I > 0` by `log(I / Iₑ) ≤ I / Iₑ - 1`. -/
theorem lyapunovV₃_nonneg {Iₑ I : ℝ} (hIₑ : 0 < Iₑ) (hI : 0 < I) :
    0 ≤ lyapunovV₃ Iₑ I := by
  have hlog : Real.log (I / Iₑ) ≤ I / Iₑ - 1 := Real.log_le_sub_one_of_pos (div_pos hI hIₑ)
  have hmul : 0 ≤ Iₑ * (I / Iₑ - 1 - Real.log (I / Iₑ)) := mul_nonneg hIₑ.le (by linarith)
  have hid : lyapunovV₃ Iₑ I = Iₑ * (I / Iₑ - 1 - Real.log (I / Iₑ)) := by
    rw [lyapunovV₃_def]
    have hc : Iₑ * (I / Iₑ) = I := mul_div_cancel₀ I hIₑ.ne'
    linarith
  linarith

/-- Nonnegativity of the composite Lyapunov function `V(S, I, x)` for `Iₑ, I > 0` and
`xₑ, x ∈ (0, 1)`. -/
theorem lyapunovV_nonneg (p : ModelParams) {Sₑ Iₑ xₑ S I x : ℝ}
    (hIₑ : 0 < Iₑ) (hxₑ : xₑ ∈ Set.Ioo (0 : ℝ) 1) (hI : 0 < I) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ lyapunovV p Sₑ Iₑ xₑ S I x := by
  rw [lyapunovV_def]
  have h1 : 0 ≤ (p.μ / p.κ) * lyapunovV₁ xₑ x :=
    mul_nonneg (div_nonneg p.hμ.le p.hκ.le) (lyapunovV₁_nonneg hxₑ hx)
  have h2 : 0 ≤ lyapunovV₂ Sₑ Iₑ S I := lyapunovV₂_nonneg Sₑ Iₑ S I
  have h3 : 0 ≤ ((2 * p.μ + p.γ) / p.β) * lyapunovV₃ Iₑ I := by
    have hnum : 0 ≤ 2 * p.μ + p.γ := by linarith [p.hμ, p.hγ]
    exact mul_nonneg (div_nonneg hnum p.hβ.le) (lyapunovV₃_nonneg hIₑ hI)
  linarith

/-- At any interior endemic equilibrium `(Sₑ, Iₑ, xₑ)`, `Sₑ = 1 / R₀`. -/
theorem IsInteriorEndemicEquilibrium.Sₑ_eq_inv_R₀ {p : ModelParams} {Sₑ Iₑ xₑ : ℝ}
    (heq : IsInteriorEndemicEquilibrium p Sₑ Iₑ xₑ) :
    Sₑ = 1 / p.R₀ := by
  rcases heq with ⟨hIₑ, -, -, hI0, -⟩
  rw [ModelParams.sirDriftI_def] at hI0
  have hβS : p.β * Sₑ = p.μ + p.γ := by
    have hfac : (p.β * Sₑ - (p.μ + p.γ)) * Iₑ = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h0
    · linarith
    · exact absurd h0 hIₑ.ne'
  rw [ModelParams.R₀_def, one_div, inv_div]
  exact eq_div_of_mul_eq p.hβ.ne' (by linarith)

/-- At any interior endemic equilibrium `(Sₑ, Iₑ, xₑ)`, `0 < Sₑ`, `Sₑ < 1`, and `Iₑ < 1`. -/
theorem IsInteriorEndemicEquilibrium.bounds {p : ModelParams} {Sₑ Iₑ xₑ : ℝ}
    (heq : IsInteriorEndemicEquilibrium p Sₑ Iₑ xₑ) :
    0 < Sₑ ∧ Sₑ < 1 ∧ Iₑ < 1 := by
  have hSₑ : Sₑ = 1 / p.R₀ := heq.Sₑ_eq_inv_R₀
  have hSₑ_pos : 0 < Sₑ := by rw [hSₑ]; exact one_div_pos.mpr p.R₀_pos
  rcases heq with ⟨hIₑ, hxₑ, hS0, hI0, -⟩
  rw [ModelParams.sirDriftS_def] at hS0
  rw [ModelParams.sirDriftI_def] at hI0
  have hsum : p.μ * (Sₑ + Iₑ) + p.γ * Iₑ = p.μ * (1 - xₑ) := by linarith
  have hSI_lt : Sₑ + Iₑ < 1 := by
    nlinarith [p.hμ, p.hγ, hxₑ.1, hxₑ.2]
  exact ⟨hSₑ_pos, by linarith, by linarith⟩

/-- When `1 < p.R₀`, `(p.δ, p.ω) ∈ region5₁ p ∪ region5₂ p`, and `p.δ < (1 / 4) * p.κ * p.sigmaSq`,
the equilibrium `equilibriumE₅ p` is an interior endemic equilibrium. -/
theorem isInteriorEndemicEquilibrium_equilibriumE₅ (p : ModelParams)
    (hR₀ : 1 < p.R₀) (hreg : (p.δ, p.ω) ∈ region5₁ p ∪ region5₂ p)
    (hδ : p.δ < (1 / 4 : ℝ) * p.κ * p.sigmaSq) :
    IsInteriorEndemicEquilibrium p
      (equilibriumE₅ p).1 (equilibriumE₅ p).2.1 (equilibriumE₅ p).2.2 := by
  have hμγ_pos : 0 < p.μ + p.γ := add_pos_of_pos_of_nonneg p.hμ p.hγ
  have hR₀_pos : 0 < p.R₀ := p.R₀_pos
  have hinv_lt : 1 / p.R₀ < 1 := (div_lt_one hR₀_pos).mpr hR₀
  have h1R : 0 < 1 - 1 / p.R₀ := sub_pos.mpr hinv_lt
  have hκ_pos : 0 < p.κ := p.hκ
  have hsig_nn : 0 ≤ p.sigmaSq := p.sigmaSq_nonneg
  have h2δ : 0 < p.κ * p.σ₂ ^ 2 + p.κ * p.σ₃ ^ 2 - 2 * p.δ := by
    rw [ModelParams.sigmaSq_def] at hδ
    nlinarith [mul_nonneg hκ_pos.le hsig_nn]
  have hD_pos : 0 < p.μ + (p.κ * p.σ₂ ^ 2 + p.κ * p.σ₃ ^ 2 - 2 * p.δ) * (p.μ + p.γ) := by
    nlinarith [p.hμ]
  have hreg1 : (p.δ, p.ω) ∈ region5₁ p := by
    rcases hreg with h1 | h2
    · exact h1
    · exfalso
      rw [mem_region5₂_iff] at h2
      rcases h2 with ⟨-, -, hlo, hhi⟩
      have hid : -(p.κ * p.σ₂ ^ 2 + p.κ * p.σ₃ ^ 2 - 2 * p.δ) +
            (1 / p.R₀) * (p.κ * p.σ₂ ^ 2 + p.κ * p.σ₃ ^ 2 - 2 * p.δ) =
          (-p.κ * p.σ₂ ^ 2 + (1 / p.R₀) * p.κ * (p.σ₂ ^ 2 + p.σ₃ ^ 2) + p.δ * (1 - 2 / p.R₀)) -
            (-p.δ + p.κ * p.σ₃ ^ 2) := by ring
      have hdiff : p.μ / (p.μ + p.γ) * (1 - 1 / p.R₀) <
          -(p.κ * p.σ₂ ^ 2 + p.κ * p.σ₃ ^ 2 - 2 * p.δ) +
            (1 / p.R₀) * (p.κ * p.σ₂ ^ 2 + p.κ * p.σ₃ ^ 2 - 2 * p.δ) := by
        linarith
      have hpos_lhs : 0 < p.μ / (p.μ + p.γ) * (1 - 1 / p.R₀) :=
        mul_pos (div_pos p.hμ hμγ_pos) h1R
      have hneg_rhs : -(p.κ * p.σ₂ ^ 2 + p.κ * p.σ₃ ^ 2 - 2 * p.δ) +
          (1 / p.R₀) * (p.κ * p.σ₂ ^ 2 + p.κ * p.σ₃ ^ 2 - 2 * p.δ) < 0 := by
        nlinarith
      linarith
  rw [mem_region5₁_iff] at hreg1
  rcases hreg1 with ⟨-, -, hlo, hhi⟩
  have hN_pos : 0 < p.μ * (1 - 1 / p.R₀) + (p.κ * p.σ₃ ^ 2 - p.δ - p.ω) * (p.μ + p.γ) := by
    have h1 : 0 < (p.μ / (p.μ + p.γ)) * (1 - 1 / p.R₀) + (p.κ * p.σ₃ ^ 2 - p.δ - p.ω) := by
      linarith
    have hmul := mul_lt_mul_of_pos_right h1 hμγ_pos
    have hc : ((p.μ / (p.μ + p.γ)) * (1 - 1 / p.R₀) + (p.κ * p.σ₃ ^ 2 - p.δ - p.ω)) *
        (p.μ + p.γ) = p.μ * (1 - 1 / p.R₀) + (p.κ * p.σ₃ ^ 2 - p.δ - p.ω) * (p.μ + p.γ) := by
      field_simp [hμγ_pos.ne']
    linarith
  have hx₅_pos : 0 < x₅ p := by
    rw [x₅_def]; exact div_pos hN_pos hD_pos
  have hrem_pos : 0 < 1 - 1 / p.R₀ - x₅ p := by
    have h1 : 0 < p.ω - (-p.κ * p.σ₂ ^ 2 + (1 / p.R₀) * p.κ * (p.σ₂ ^ 2 + p.σ₃ ^ 2) +
        p.δ * (1 - 2 / p.R₀)) := sub_pos.mpr hlo
    have hnum_pos : 0 < (1 - 1 / p.R₀) * (p.μ + (p.κ * p.σ₂ ^ 2 + p.κ * p.σ₃ ^ 2 - 2 * p.δ) *
        (p.μ + p.γ)) - (p.μ * (1 - 1 / p.R₀) + (p.κ * p.σ₃ ^ 2 - p.δ - p.ω) * (p.μ + p.γ)) := by
      have hid : (1 - 1 / p.R₀) * (p.μ + (p.κ * p.σ₂ ^ 2 + p.κ * p.σ₃ ^ 2 - 2 * p.δ) *
          (p.μ + p.γ)) - (p.μ * (1 - 1 / p.R₀) + (p.κ * p.σ₃ ^ 2 - p.δ - p.ω) * (p.μ + p.γ)) =
          (p.μ + p.γ) * (p.ω - (-p.κ * p.σ₂ ^ 2 + (1 / p.R₀) * p.κ * (p.σ₂ ^ 2 + p.σ₃ ^ 2) +
            p.δ * (1 - 2 / p.R₀))) := by ring
      rw [hid]; exact mul_pos hμγ_pos h1
    rw [x₅_def, sub_div' hD_pos.ne']
    exact div_pos hnum_pos hD_pos
  have hx₅_lt_one : x₅ p < 1 := by
    have hinv_pos : 0 < 1 / p.R₀ := one_div_pos.mpr hR₀_pos
    linarith
  have hIₑ_pos : 0 < (p.μ / (p.μ + p.γ)) * (1 - 1 / p.R₀ - x₅ p) :=
    mul_pos (div_pos p.hμ hμγ_pos) hrem_pos
  rw [isInteriorEndemicEquilibrium_iff, equilibriumE₅_def]
  refine ⟨hIₑ_pos, ⟨hx₅_pos, hx₅_lt_one⟩, ?_, ?_, ?_⟩
  · rw [ModelParams.sirDriftS_def, ModelParams.R₀_def]
    field_simp [hμγ_pos.ne', p.hβ.ne']
    ring
  · rw [ModelParams.sirDriftI_def, ModelParams.R₀_def]
    field_simp [hμγ_pos.ne', p.hβ.ne']
    ring
  · rw [ModelParams.sirDriftX_def]
    have hbr : -p.ω + (p.μ / (p.μ + p.γ)) * (1 - 1 / p.R₀ - x₅ p) + p.δ * (2 * x₅ p - 1) +
        p.κ * (p.σ₃ ^ 2 - (p.σ₂ ^ 2 + p.σ₃ ^ 2) * x₅ p) = 0 := by
      rw [x₅_def]
      set D := p.μ + (p.κ * p.σ₂ ^ 2 + p.κ * p.σ₃ ^ 2 - 2 * p.δ) * (p.μ + p.γ)
      have hD_ne : D ≠ 0 := hD_pos.ne'
      field_simp [hμγ_pos.ne', hD_ne]
      ring
    rw [hbr, mul_zero]

end Definitions

/-! ### 2. Private Calculus, Itô Differential, and Drift-Bound Helpers -/

section Helpers

private lemma integral_Ioc_nnvolume_eq_intervalIntegral (f : ℝ≥0 → ℝ) (t : ℝ≥0) :
    ∫ s in Ioc 0 t, f s ∂nnvolume = ∫ s in (0 : ℝ)..(t : ℝ), f s.toNNReal := by
  have hsub : Ioc (0 : ℝ) (t : ℝ) ⊆ range ((↑) : ℝ≥0 → ℝ) := fun x hx ↦ ⟨⟨x, hx.1.le⟩, rfl⟩
  have hmap : (nnvolume.restrict (Ioc 0 t)).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Ioc (0 : ℝ) (t : ℝ)) := by
    rw [nnvolume_def, ← NNReal.comap_volume_restrict_Ioc,
      NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap,
      Measure.restrict_restrict NNReal.isClosedEmbedding_coe.isClosed_range.measurableSet,
      inter_eq_right.mpr hsub]
  have h1 := NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map
    (μ := nnvolume.restrict (Ioc 0 t)) (g := fun s : ℝ ↦ f s.toNNReal)
  rw [hmap, ← intervalIntegral.integral_of_le t.coe_nonneg] at h1
  exact (MeasureTheory.integral_congr_ae (.of_forall fun s ↦ by simp)).trans h1.symm

private lemma integrableOn_Ioc_nnvolume_of_continuous {f : ℝ≥0 → ℝ} (hf : Continuous f)
    (t : ℝ≥0) : IntegrableOn f (Ioc 0 t) nnvolume :=
  (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

private lemma tendsto_nnreal_coe_atTop : Tendsto ((↑) : ℝ≥0 → ℝ) atTop atTop :=
  NNReal.tendsto_coe_atTop.mpr tendsto_id

private lemma tendsto_real_toNNReal_atTop : Tendsto Real.toNNReal atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨(b : ℝ), fun _ ht ↦ by simpa using Real.toNNReal_le_toNNReal ht⟩

private lemma contDiffOn_lyapunovV₁_Ioo {xₑ : ℝ} (hxₑ : xₑ ∈ Set.Ioo (0 : ℝ) 1) :
    ContDiffOn ℝ 2 (lyapunovV₁ xₑ) (Set.Ioo (0 : ℝ) 1) := by
  have h1 : ContDiffOn ℝ 2 (fun y : ℝ ↦ -xₑ * Real.log (y / xₑ)) (Set.Ioo (0 : ℝ) 1) :=
    contDiffOn_const.mul ((contDiffOn_id.div_const xₑ).log fun _ hy ↦
      (div_pos hy.1 hxₑ.1).ne')
  have h2 : ContDiffOn ℝ 2 (fun y : ℝ ↦ (1 - xₑ) * Real.log ((1 - y) / (1 - xₑ)))
      (Set.Ioo (0 : ℝ) 1) :=
    contDiffOn_const.mul (((contDiffOn_const.sub contDiffOn_id).div_const (1 - xₑ)).log
      fun _ hy ↦ (div_pos (sub_pos.mpr hy.2) (sub_pos.mpr hxₑ.2)).ne')
  exact h1.sub h2

private lemma deriv_lyapunovV₁_of_mem_Ioo {xₑ y : ℝ}
    (hxₑ : xₑ ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (lyapunovV₁ xₑ) y = (y - xₑ) / (y * (1 - y)) := by
  have hxₑ0 : xₑ ≠ 0 := hxₑ.1.ne'
  have hxₑ1 : 1 - xₑ ≠ 0 := (sub_pos.mpr hxₑ.2).ne'
  have hy0 : y ≠ 0 := hy.1.ne'
  have hy1 : 1 - y ≠ 0 := (sub_pos.mpr hy.2).ne'
  have hd1 := (((hasDerivAt_id y).div_const xₑ).log (div_pos hy.1 hxₑ.1).ne').const_mul (-xₑ)
  have hd2 := ((((hasDerivAt_id y).const_sub 1).div_const (1 - xₑ)).log
    (div_pos (sub_pos.mpr hy.2) (sub_pos.mpr hxₑ.2)).ne').const_mul (1 - xₑ)
  have hd : HasDerivAt (lyapunovV₁ xₑ) _ y := hd1.sub hd2
  rw [hd.deriv]
  simp only [id_eq]
  field_simp [hxₑ0, hxₑ1, hy0, hy1]
  ring

private lemma deriv2_lyapunovV₁_of_mem_Ioo {xₑ y : ℝ}
    (hxₑ : xₑ ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (deriv (lyapunovV₁ xₑ)) y = xₑ / y ^ 2 + (1 - xₑ) / (1 - y) ^ 2 := by
  have hy0 : y ≠ 0 := hy.1.ne'
  have hy1 : 1 - y ≠ 0 := (sub_pos.mpr hy.2).ne'
  have hev : deriv (lyapunovV₁ xₑ) =ᶠ[𝓝 y] fun z : ℝ ↦ -xₑ * z⁻¹ + (1 - xₑ) * (1 - z)⁻¹ := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
    rw [deriv_lyapunovV₁_of_mem_Ioo hxₑ hz]
    field_simp [hz.1.ne', (sub_pos.mpr hz.2).ne']; ring
  have hd : HasDerivAt (fun z : ℝ ↦ -xₑ * z⁻¹ + (1 - xₑ) * (1 - z)⁻¹)
      (-xₑ * (-(y ^ 2)⁻¹) + (1 - xₑ) * (-((1 - y) ^ 2)⁻¹ * (-1))) y :=
    ((hasDerivAt_inv hy0).const_mul (-xₑ)).add
      (((hasDerivAt_inv hy1).comp y ((hasDerivAt_id y).const_sub 1)).const_mul (1 - xₑ))
  rw [hev.deriv_eq, hd.deriv]
  field_simp [hy0, hy1]

private lemma contDiff_lyapunovV₂_diag (Sₑ Iₑ : ℝ) :
    ContDiff ℝ 2 (fun y : ℝ ↦ (1 / 2 : ℝ) * (y - (Sₑ + Iₑ)) ^ 2) :=
  contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2)

private lemma deriv_lyapunovV₂_diag (Sₑ Iₑ y : ℝ) :
    deriv (fun z : ℝ ↦ (1 / 2 : ℝ) * (z - (Sₑ + Iₑ)) ^ 2) y = y - (Sₑ + Iₑ) := by
  have hd : HasDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) * (z - (Sₑ + Iₑ)) ^ 2)
      ((1 / 2 : ℝ) * ((2 : ℕ) * (y - (Sₑ + Iₑ)) ^ (2 - 1) * 1)) y :=
    (((hasDerivAt_id y).sub_const (Sₑ + Iₑ)).pow 2).const_mul (1 / 2 : ℝ)
  rw [hd.deriv]; push_cast; ring

private lemma deriv2_lyapunovV₂_diag (Sₑ Iₑ y : ℝ) :
    deriv (deriv (fun z : ℝ ↦ (1 / 2 : ℝ) * (z - (Sₑ + Iₑ)) ^ 2)) y = 1 := by
  have heq : deriv (fun z : ℝ ↦ (1 / 2 : ℝ) * (z - (Sₑ + Iₑ)) ^ 2) =
      fun z : ℝ ↦ z - (Sₑ + Iₑ) := funext (deriv_lyapunovV₂_diag Sₑ Iₑ)
  rw [heq]
  exact ((hasDerivAt_id y).sub_const (Sₑ + Iₑ)).deriv

private lemma contDiffOn_lyapunovV₃_Ioi {Iₑ : ℝ} (hIₑ : 0 < Iₑ) :
    ContDiffOn ℝ 2 (lyapunovV₃ Iₑ) (Set.Ioi (0 : ℝ)) :=
  (contDiffOn_id.sub contDiffOn_const).sub
    (contDiffOn_const.mul ((contDiffOn_id.div_const Iₑ).log fun _ hy ↦
      (div_pos hy hIₑ).ne'))

private lemma deriv_lyapunovV₃_of_pos {Iₑ y : ℝ} (hIₑ : 0 < Iₑ) (hy : 0 < y) :
    deriv (lyapunovV₃ Iₑ) y = (y - Iₑ) / y := by
  have hd : HasDerivAt (lyapunovV₃ Iₑ) _ y :=
    ((hasDerivAt_id y).sub_const Iₑ).sub
      ((((hasDerivAt_id y).div_const Iₑ).log (div_pos hy hIₑ).ne').const_mul Iₑ)
  rw [hd.deriv]
  simp only [id_eq]
  field_simp [hIₑ.ne', hy.ne']

private lemma deriv2_lyapunovV₃_of_pos {Iₑ y : ℝ} (hIₑ : 0 < Iₑ) (hy : 0 < y) :
    deriv (deriv (lyapunovV₃ Iₑ)) y = Iₑ / y ^ 2 := by
  have hev : deriv (lyapunovV₃ Iₑ) =ᶠ[𝓝 y] fun z : ℝ ↦ 1 - Iₑ * z⁻¹ := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with z hz
    rw [deriv_lyapunovV₃_of_pos hIₑ hz]
    field_simp [hz.ne']
  have hd : HasDerivAt (fun z : ℝ ↦ 1 - Iₑ * z⁻¹) (0 - Iₑ * (-(y ^ 2)⁻¹)) y :=
    (hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_inv hy.ne').const_mul Iₑ)
  rw [hev.deriv_eq, hd.deriv]
  ring

private lemma ae_lyapunovV₁_ito_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    {p : ModelParams} {S I x : ℝ≥0 → Ω → ℝ}
    (hsol : IsCoupledSIRSolution ℱ P W₁ W₂ p S I x)
    (hx_in : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, x t ω ∈ Set.Ioo (0 : ℝ) 1)
    {Sₑ Iₑ xₑ : ℝ} (heq : IsInteriorEndemicEquilibrium p Sₑ Iₑ xₑ) :
    let H₂ : ℝ≥0 → Ω → ℝ := fun s ω ↦ p.μ * Real.sqrt p.sigmaSq * (max 0 (min 1 (x s ω)) - xₑ)
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (p.μ / p.κ) * lyapunovV₁ xₑ (x t ω) =
        (p.μ / p.κ) * lyapunovV₁ xₑ (x 0 ω) +
          ∫ s in Ioc 0 t,
            (p.μ * (x s ω - xₑ) * (I s ω - Iₑ) -
              p.μ * ((1 / 2 : ℝ) * p.κ * p.sigmaSq - 2 * p.δ) * (x s ω - xₑ) ^ 2 +
              (1 / 2 : ℝ) * p.μ * p.κ * p.sigmaSq * xₑ * (1 - xₑ)) ∂nnvolume +
          hsol.hW₂.localItoIntegral H₂ t ω) ∧
    (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ hsol.hW₂.localItoIntegral H₂ t ω / (t : ℝ)) atTop (𝓝 0)) := by
  intro H₂
  have hxₑ : xₑ ∈ Set.Ioo (0 : ℝ) 1 := heq.2.1
  have hX0 : p.sirDriftX Sₑ Iₑ xₑ = 0 := heq.2.2.2.2
  have hito := hsol.hx_ito.comp_contDiffOn_indist isOpen_Ioo (contDiffOn_lyapunovV₁_Ioo hxₑ) hx_in
  let H₂_orig : ℝ≥0 → Ω → ℝ := fun s ω ↦
    deriv (lyapunovV₁ xₑ) (x s ω) * p.sirDiffX (S s ω) (I s ω) (x s ω)
  let H₂_scaled : ℝ≥0 → Ω → ℝ := fun s ω ↦ (p.μ / p.κ) * H₂_orig s ω
  have hH₂_pred : IsStronglyPredictable ℱ H₂ :=
    (((continuous_const.max (continuous_const.min continuous_id)).sub continuous_const).const_mul
      (p.μ * Real.sqrt p.sigmaSq)).comp_stronglyMeasurable hsol.hx_ito.isStronglyPredictable_X
  have hH₂_bd : ∀ t ω, |H₂ t ω| ≤ p.μ * Real.sqrt p.sigmaSq := fun t ω ↦ by
    have h01 : 0 ≤ max 0 (min 1 (x t ω)) ∧ max 0 (min 1 (x t ω)) ≤ 1 :=
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have habs : |max 0 (min 1 (x t ω)) - xₑ| ≤ 1 := abs_sub_le_iff.mpr
      ⟨by linarith [hxₑ.1], by linarith [hxₑ.2]⟩
    have hc_nn : 0 ≤ p.μ * Real.sqrt p.sigmaSq := mul_nonneg p.hμ.le (Real.sqrt_nonneg _)
    dsimp only [H₂]
    rw [abs_mul, abs_of_nonneg hc_nn]
    exact mul_le_of_le_one_right hc_nn habs
  have hH₂_loc : LocallyBrownianIntegrable ℱ P H₂ := by
    refine ⟨hH₂_pred, ?_⟩
    filter_upwards with ω T
    rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
    have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 T)) :=
      ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
    exact MemLp.of_bound
      ((hH₂_pred.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (p.μ * Real.sqrt p.sigmaSq)
      (.of_forall fun s ↦ by simpa only [Real.norm_eq_abs] using hH₂_bd s ω)
  have hH₂orig_loc : LocallyBrownianIntegrable ℱ P H₂_orig := by
    have hmeas : Measurable (lyapunovV₁ xₑ) :=
      (measurable_const.mul (Real.measurable_log.comp (measurable_id.div_const xₑ))).sub
        (measurable_const.mul
          (Real.measurable_log.comp ((measurable_const.sub measurable_id).div_const (1 - xₑ))))
    have h1 := hsol.hx_ito.comp_contDiffOn isOpen_Ioo (contDiffOn_lyapunovV₁_Ioo hxₑ) hmeas hx_in
    exact h1.locallyBrownianIntegrable_diff
  have hH₂scaled_pred : IsStronglyPredictable ℱ H₂_scaled :=
    hH₂orig_loc.isStronglyPredictable.const_mul (p.μ / p.κ)
  have heq_m : hsol.hW₂.localItoIntegral H₂ ≡ᵐ[P] hsol.hW₂.localItoIntegral H₂_scaled := by
    refine hsol.hW₂.localItoIntegral_congr_indist hsol.hW₂_cont hH₂_loc hH₂scaled_pred fun T ↦ ?_
    filter_upwards [hsol.ae_in_simplex, hx_in] with ω hsim hxω
    refine .of_forall fun s ↦ ?_
    have hs01 := mem_invariantSimplex_iff.mp (hsim s)
    dsimp only [H₂, H₂_scaled, H₂_orig]
    rw [min_eq_right hs01.2.2.2.2, max_eq_right hs01.2.2.2.1,
      deriv_lyapunovV₁_of_mem_Ioo hxₑ (hxω s), ModelParams.sirDiffX_def, ModelParams.sigmaSq_def]
    field_simp [p.hκ.ne', (hxω s).1.ne', (sub_pos.mpr (hxω s).2).ne']
  have hscale_m : hsol.hW₂.localItoIntegral H₂_scaled ≡ᵐ[P]
      fun t ω ↦ (p.μ / p.κ) * hsol.hW₂.localItoIntegral H₂_orig t ω :=
    hsol.hW₂.localItoIntegral_const_mul_indist hsol.hW₂_cont (p.μ / p.κ) hH₂orig_loc
  have hbr0 : -p.ω + Iₑ + p.δ * (2 * xₑ - 1) +
      p.κ * (p.σ₃ ^ 2 - (p.σ₂ ^ 2 + p.σ₃ ^ 2) * xₑ) = 0 := by
    rw [ModelParams.sirDriftX_def] at hX0
    have hfac : (p.κ * xₑ * (1 - xₑ)) *
        (-p.ω + Iₑ + p.δ * (2 * xₑ - 1) + p.κ * (p.σ₃ ^ 2 - (p.σ₂ ^ 2 + p.σ₃ ^ 2) * xₑ)) = 0 :=
      hX0
    rcases mul_eq_zero.mp hfac with h0 | h0
    · exact absurd h0 (by have := p.hκ; have := hxₑ.1; have := sub_pos.mpr hxₑ.2; positivity)
    · exact h0
  refine ⟨?_, ae_tendsto_localItoIntegral_div_id_zero_of_bdd hsol.hW₂ hsol.hW₂_cont hH₂_pred
    ⟨p.μ * Real.sqrt p.sigmaSq, hH₂_bd⟩⟩
  filter_upwards [hito, hx_in, heq_m, hscale_m] with ω hω hxω hm hsc t
  have h1 := hω t
  have hInt : ∫ s in Ioc 0 t,
      (deriv (lyapunovV₁ xₑ) (x s ω) * p.sirDriftX (S s ω) (I s ω) (x s ω) +
        (1 / 2 : ℝ) * deriv (deriv (lyapunovV₁ xₑ)) (x s ω) *
          (p.sirDiffX (S s ω) (I s ω) (x s ω)) ^ 2) ∂nnvolume =
      ∫ s in Ioc 0 t,
        ((p.κ / p.μ) *
          (p.μ * (x s ω - xₑ) * (I s ω - Iₑ) -
            p.μ * ((1 / 2 : ℝ) * p.κ * p.sigmaSq - 2 * p.δ) * (x s ω - xₑ) ^ 2 +
            (1 / 2 : ℝ) * p.μ * p.κ * p.sigmaSq * xₑ * (1 - xₑ))) ∂nnvolume := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    have hxs := hxω s
    have hsq : Real.sqrt (p.σ₂ ^ 2 + p.σ₃ ^ 2) ^ 2 = p.σ₂ ^ 2 + p.σ₃ ^ 2 :=
      Real.sq_sqrt (by positivity)
    rw [deriv_lyapunovV₁_of_mem_Ioo hxₑ hxs, deriv2_lyapunovV₁_of_mem_Ioo hxₑ hxs,
      ModelParams.sirDriftX_def, ModelParams.sirDiffX_def, ModelParams.sigmaSq_def]
    have hrel : -p.ω + I s ω + p.δ * (2 * x s ω - 1) +
        p.κ * (p.σ₃ ^ 2 - (p.σ₂ ^ 2 + p.σ₃ ^ 2) * x s ω) =
        (I s ω - Iₑ) - (p.κ * (p.σ₂ ^ 2 + p.σ₃ ^ 2) - 2 * p.δ) * (x s ω - xₑ) := by
      linarith
    rw [hrel]
    calc (x s ω - xₑ) / (x s ω * (1 - x s ω)) *
          (p.κ * x s ω * (1 - x s ω) *
            ((I s ω - Iₑ) - (p.κ * (p.σ₂ ^ 2 + p.σ₃ ^ 2) - 2 * p.δ) * (x s ω - xₑ))) +
          1 / 2 * (xₑ / x s ω ^ 2 + (1 - xₑ) / (1 - x s ω) ^ 2) *
            (p.κ * Real.sqrt (p.σ₂ ^ 2 + p.σ₃ ^ 2) * x s ω * (1 - x s ω)) ^ 2
        = p.κ * (x s ω - xₑ) *
            ((I s ω - Iₑ) - (p.κ * (p.σ₂ ^ 2 + p.σ₃ ^ 2) - 2 * p.δ) * (x s ω - xₑ)) +
          1 / 2 * (xₑ * (1 - x s ω) ^ 2 + (1 - xₑ) * x s ω ^ 2) *
            p.κ ^ 2 * Real.sqrt (p.σ₂ ^ 2 + p.σ₃ ^ 2) ^ 2 := by
          field_simp [hxs.1.ne', (sub_pos.mpr hxs.2).ne']
      _ = (p.κ / p.μ) *
            (p.μ * (x s ω - xₑ) * (I s ω - Iₑ) -
              p.μ * ((1 / 2 : ℝ) * p.κ * (p.σ₂ ^ 2 + p.σ₃ ^ 2) - 2 * p.δ) * (x s ω - xₑ) ^ 2 +
              1 / 2 * p.μ * p.κ * (p.σ₂ ^ 2 + p.σ₃ ^ 2) * xₑ * (1 - xₑ)) := by
          rw [hsq]; field_simp [p.hμ.ne']; ring
  have hM_eq : (p.μ / p.κ) * hsol.hW₂.localItoIntegral H₂_orig t ω =
      hsol.hW₂.localItoIntegral H₂ t ω :=
    (hsc t).symm.trans (hm t).symm
  rw [hInt, MeasureTheory.integral_const_mul] at h1
  have hmul := congrArg ((p.μ / p.κ) * ·) h1
  rw [mul_add, mul_add, ← mul_assoc, div_mul_div_cancel₀ p.hκ.ne', div_self p.hμ.ne', one_mul,
    hM_eq] at hmul
  exact hmul

private lemma ae_lyapunovV₂_ito_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    {p : ModelParams} {S I x : ℝ≥0 → Ω → ℝ}
    (hsol : IsCoupledSIRSolution ℱ P W₁ W₂ p S I x)
    {Sₑ Iₑ xₑ : ℝ} (heq : IsInteriorEndemicEquilibrium p Sₑ Iₑ xₑ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      lyapunovV₂ Sₑ Iₑ (S t ω) (I t ω) =
        lyapunovV₂ Sₑ Iₑ (S 0 ω) (I 0 ω) +
          ∫ s in Ioc 0 t,
            (-p.μ * (S s ω - Sₑ) ^ 2 - (p.μ + p.γ) * (I s ω - Iₑ) ^ 2 -
              p.μ * (S s ω - Sₑ) * (x s ω - xₑ) -
              (2 * p.μ + p.γ) * (I s ω - Iₑ) * (S s ω - Sₑ) -
              p.μ * (x s ω - xₑ) * (I s ω - Iₑ)) ∂nnvolume := by
  have hSI := hsol.hS_ito.add hsol.hI_ito
  have hito := (hSI.comp_contDiff (contDiff_lyapunovV₂_diag Sₑ Iₑ)).eq_indist
  have hdiff0 : (fun s ω ↦
      deriv (fun z : ℝ ↦ (1 / 2 : ℝ) * (z - (Sₑ + Iₑ)) ^ 2) ((S + I) s ω) *
        ((fun t' ω' ↦ p.sirDiffS (S t' ω') (I t' ω') (x t' ω')) +
          fun t' ω' ↦ p.sirDiffI (S t' ω') (I t' ω') (x t' ω')) s ω) = 0 := by
    ext s ω
    simp [ModelParams.sirDiffS_def, ModelParams.sirDiffI_def]
  have hS0 : p.sirDriftS Sₑ Iₑ xₑ = 0 := heq.2.2.1
  have hI0 : p.sirDriftI Sₑ Iₑ xₑ = 0 := heq.2.2.2.1
  rw [ModelParams.sirDriftS_def] at hS0
  rw [ModelParams.sirDriftI_def] at hI0
  filter_upwards [hito, hSI.isFilteredPreBrownian.localItoIntegral_zero_indist hsol.hW₁_cont]
    with ω hω hz t
  have h1 := hω t
  have hzt : hSI.isFilteredPreBrownian.localItoIntegral (fun s ω' ↦
      deriv (fun z : ℝ ↦ (1 / 2 : ℝ) * (z - (Sₑ + Iₑ)) ^ 2) ((S + I) s ω') *
        ((fun t' ω'' ↦ p.sirDiffS (S t' ω'') (I t' ω'') (x t' ω'')) +
          fun t' ω'' ↦ p.sirDiffI (S t' ω'') (I t' ω'') (x t' ω'')) s ω') t ω = 0 := by
    have hcongr := congrArg (fun g ↦ hSI.isFilteredPreBrownian.localItoIntegral g t ω) hdiff0
    simpa using hcongr.trans (hz t)
  have hInt : ∫ s in Ioc 0 t,
      (deriv (fun z : ℝ ↦ (1 / 2 : ℝ) * (z - (Sₑ + Iₑ)) ^ 2) ((S + I) s ω) *
        ((fun t' ω' ↦ p.sirDriftS (S t' ω') (I t' ω') (x t' ω')) +
          fun t' ω' ↦ p.sirDriftI (S t' ω') (I t' ω') (x t' ω')) s ω +
        (1 / 2 : ℝ) * deriv (deriv (fun z : ℝ ↦ (1 / 2 : ℝ) * (z - (Sₑ + Iₑ)) ^ 2)) ((S + I) s ω) *
          (((fun t' ω' ↦ p.sirDiffS (S t' ω') (I t' ω') (x t' ω')) +
            fun t' ω' ↦ p.sirDiffI (S t' ω') (I t' ω') (x t' ω')) s ω) ^ 2) ∂nnvolume =
      ∫ s in Ioc 0 t,
        (-p.μ * (S s ω - Sₑ) ^ 2 - (p.μ + p.γ) * (I s ω - Iₑ) ^ 2 -
          p.μ * (S s ω - Sₑ) * (x s ω - xₑ) -
          (2 * p.μ + p.γ) * (I s ω - Iₑ) * (S s ω - Sₑ) -
          p.μ * (x s ω - xₑ) * (I s ω - Iₑ)) ∂nnvolume := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    simp only [Pi.add_apply, deriv_lyapunovV₂_diag, deriv2_lyapunovV₂_diag,
      ModelParams.sirDriftS_def, ModelParams.sirDriftI_def,
      ModelParams.sirDiffS_def, ModelParams.sirDiffI_def]
    have h_alg : (S s ω + I s ω - (Sₑ + Iₑ)) *
        (p.μ * (1 - x s ω) - p.β * S s ω * I s ω - p.μ * S s ω +
          (p.β * S s ω * I s ω - (p.μ + p.γ) * I s ω)) +
        1 / 2 * 1 * (-p.σ₁ * S s ω * I s ω + p.σ₁ * S s ω * I s ω) ^ 2 =
        (S s ω - Sₑ + (I s ω - Iₑ)) *
          (-p.μ * (x s ω - xₑ) - p.μ * (S s ω - Sₑ) - (p.μ + p.γ) * (I s ω - Iₑ)) +
          (S s ω - Sₑ + (I s ω - Iₑ)) *
            (p.μ * (1 - xₑ) - p.β * Sₑ * Iₑ - p.μ * Sₑ +
              (p.β * Sₑ * Iₑ - (p.μ + p.γ) * Iₑ)) := by ring
    rw [h_alg, hS0, hI0]
    ring
  have hval_t : (1 / 2 : ℝ) * ((S + I) t ω - (Sₑ + Iₑ)) ^ 2 = lyapunovV₂ Sₑ Iₑ (S t ω) (I t ω) := by
    simp only [Pi.add_apply, lyapunovV₂_def]; ring
  have hval_0 : (1 / 2 : ℝ) * ((S + I) 0 ω - (Sₑ + Iₑ)) ^ 2 = lyapunovV₂ Sₑ Iₑ (S 0 ω) (I 0 ω) := by
    simp only [Pi.add_apply, lyapunovV₂_def]; ring
  rw [hval_t, hval_0, hInt, hzt, add_zero] at h1
  exact h1

private lemma ae_lyapunovV₃_ito_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    {p : ModelParams} {S I x : ℝ≥0 → Ω → ℝ}
    (hsol : IsCoupledSIRSolution ℱ P W₁ W₂ p S I x)
    (hI_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < I t ω)
    {Sₑ Iₑ xₑ : ℝ} (heq : IsInteriorEndemicEquilibrium p Sₑ Iₑ xₑ) :
    let c₃ : ℝ := (2 * p.μ + p.γ) / p.β
    let H₁ : ℝ≥0 → Ω → ℝ := fun s ω ↦
      c₃ * p.σ₁ * max 0 (min 1 (S s ω)) * (max 0 (min 1 (I s ω)) - Iₑ)
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      c₃ * lyapunovV₃ Iₑ (I t ω) =
        c₃ * lyapunovV₃ Iₑ (I 0 ω) +
          ∫ s in Ioc 0 t,
            ((2 * p.μ + p.γ) * (I s ω - Iₑ) * (S s ω - Sₑ) +
              (1 / 2 : ℝ) * c₃ * p.σ₁ ^ 2 * Iₑ * (S s ω) ^ 2) ∂nnvolume +
          hsol.hW₁.localItoIntegral H₁ t ω) ∧
    (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ hsol.hW₁.localItoIntegral H₁ t ω / (t : ℝ)) atTop (𝓝 0)) := by
  intro c₃ H₁
  have hIₑ : 0 < Iₑ := heq.1
  have hIₑ_lt_one : Iₑ < 1 := heq.bounds.2.2
  have hI0 : p.sirDriftI Sₑ Iₑ xₑ = 0 := heq.2.2.2.1
  have hito := hsol.hI_ito.comp_contDiffOn_indist isOpen_Ioi (contDiffOn_lyapunovV₃_Ioi hIₑ) hI_pos
  let H₁_orig : ℝ≥0 → Ω → ℝ := fun s ω ↦
    deriv (lyapunovV₃ Iₑ) (I s ω) * p.sirDiffI (S s ω) (I s ω) (x s ω)
  let H₁_scaled : ℝ≥0 → Ω → ℝ := fun s ω ↦ c₃ * H₁_orig s ω
  have hc₃_nn : 0 ≤ c₃ := div_nonneg (by linarith [p.hμ, p.hγ]) p.hβ.le
  have hH₁_pred : IsStronglyPredictable ℱ H₁ :=
    (((continuous_const.max (continuous_const.min continuous_id)).comp_stronglyMeasurable
      hsol.hS_ito.isStronglyPredictable_X).const_mul (c₃ * p.σ₁)).mul
      (((continuous_const.max (continuous_const.min continuous_id)).sub
        continuous_const).comp_stronglyMeasurable hsol.hI_ito.isStronglyPredictable_X)
  have hH₁_bd : ∀ t ω, |H₁ t ω| ≤ c₃ * p.σ₁ := fun t ω ↦ by
    have hS01 : 0 ≤ max 0 (min 1 (S t ω)) ∧ max 0 (min 1 (S t ω)) ≤ 1 :=
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hI01 : 0 ≤ max 0 (min 1 (I t ω)) ∧ max 0 (min 1 (I t ω)) ≤ 1 :=
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have habs_I : |max 0 (min 1 (I t ω)) - Iₑ| ≤ 1 := abs_sub_le_iff.mpr
      ⟨by linarith, by linarith⟩
    have hc_nn : 0 ≤ c₃ * p.σ₁ := mul_nonneg hc₃_nn p.hσ₁
    dsimp only [H₁]
    rw [abs_mul, abs_mul, abs_of_nonneg hc_nn, abs_of_nonneg hS01.1]
    calc c₃ * p.σ₁ * max 0 (min 1 (S t ω)) * |max 0 (min 1 (I t ω)) - Iₑ|
        ≤ c₃ * p.σ₁ * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hS01.2 hc_nn) habs_I (abs_nonneg _)
            (mul_nonneg hc_nn zero_le_one)
      _ = c₃ * p.σ₁ := by ring
  have hH₁_loc : LocallyBrownianIntegrable ℱ P H₁ := by
    refine ⟨hH₁_pred, ?_⟩
    filter_upwards with ω T
    rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
    have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 T)) :=
      ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
    exact MemLp.of_bound
      ((hH₁_pred.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (c₃ * p.σ₁) (.of_forall fun s ↦ by simpa only [Real.norm_eq_abs] using hH₁_bd s ω)
  have hH₁orig_loc : LocallyBrownianIntegrable ℱ P H₁_orig := by
    have hmeas : Measurable (lyapunovV₃ Iₑ) :=
      (measurable_id.sub measurable_const).sub
        (measurable_const.mul (Real.measurable_log.comp (measurable_id.div_const Iₑ)))
    have h1 := hsol.hI_ito.comp_contDiffOn isOpen_Ioi (contDiffOn_lyapunovV₃_Ioi hIₑ) hmeas hI_pos
    exact h1.locallyBrownianIntegrable_diff
  have hH₁scaled_pred : IsStronglyPredictable ℱ H₁_scaled :=
    hH₁orig_loc.isStronglyPredictable.const_mul c₃
  have heq_m : hsol.hW₁.localItoIntegral H₁ ≡ᵐ[P] hsol.hW₁.localItoIntegral H₁_scaled := by
    refine hsol.hW₁.localItoIntegral_congr_indist hsol.hW₁_cont hH₁_loc hH₁scaled_pred fun T ↦ ?_
    filter_upwards [hsol.ae_in_simplex, hI_pos] with ω hsim hpos
    refine .of_forall fun s ↦ ?_
    have hs01 := mem_invariantSimplex_iff.mp (hsim s)
    dsimp only [H₁, H₁_scaled, H₁_orig]
    rw [min_eq_right (by linarith [hs01.2.2.1]), max_eq_right hs01.1,
      min_eq_right (by linarith [hs01.2.2.1]), max_eq_right hs01.2.1,
      deriv_lyapunovV₃_of_pos hIₑ (hpos s), ModelParams.sirDiffI_def]
    field_simp [(hpos s).ne']
  have hscale_m : hsol.hW₁.localItoIntegral H₁_scaled ≡ᵐ[P]
      fun t ω ↦ c₃ * hsol.hW₁.localItoIntegral H₁_orig t ω :=
    hsol.hW₁.localItoIntegral_const_mul_indist hsol.hW₁_cont c₃ hH₁orig_loc
  have hβSₑ : p.β * Sₑ = p.μ + p.γ := by
    rw [ModelParams.sirDriftI_def] at hI0
    have hfac : (p.β * Sₑ - (p.μ + p.γ)) * Iₑ = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h0
    · linarith
    · exact absurd h0 hIₑ.ne'
  refine ⟨?_, ae_tendsto_localItoIntegral_div_id_zero_of_bdd hsol.hW₁ hsol.hW₁_cont hH₁_pred
    ⟨c₃ * p.σ₁, hH₁_bd⟩⟩
  filter_upwards [hito, hI_pos, heq_m, hscale_m] with ω hω hpos hm hsc t
  have h1 := hω t
  have hInt : ∫ s in Ioc 0 t,
      (deriv (lyapunovV₃ Iₑ) (I s ω) * p.sirDriftI (S s ω) (I s ω) (x s ω) +
        (1 / 2 : ℝ) * deriv (deriv (lyapunovV₃ Iₑ)) (I s ω) *
          (p.sirDiffI (S s ω) (I s ω) (x s ω)) ^ 2) ∂nnvolume =
      ∫ s in Ioc 0 t,
        (p.β * (I s ω - Iₑ) * (S s ω - Sₑ) +
          (1 / 2 : ℝ) * p.σ₁ ^ 2 * Iₑ * (S s ω) ^ 2) ∂nnvolume := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    rw [deriv_lyapunovV₃_of_pos hIₑ (hpos s), deriv2_lyapunovV₃_of_pos hIₑ (hpos s),
      ModelParams.sirDriftI_def, ModelParams.sirDiffI_def]
    calc (I s ω - Iₑ) / I s ω * (p.β * S s ω * I s ω - (p.μ + p.γ) * I s ω) +
          1 / 2 * (Iₑ / I s ω ^ 2) * (p.σ₁ * S s ω * I s ω) ^ 2
        = (I s ω - Iₑ) * (p.β * S s ω - (p.μ + p.γ)) +
            1 / 2 * p.σ₁ ^ 2 * Iₑ * S s ω ^ 2 := by
          field_simp [(hpos s).ne']
      _ = p.β * (I s ω - Iₑ) * (S s ω - Sₑ) + 1 / 2 * p.σ₁ ^ 2 * Iₑ * S s ω ^ 2 := by
          rw [← hβSₑ]; ring
  have hM_eq : c₃ * hsol.hW₁.localItoIntegral H₁_orig t ω =
      hsol.hW₁.localItoIntegral H₁ t ω :=
    (hsc t).symm.trans (hm t).symm
  rw [hInt] at h1
  have hmul := congrArg (c₃ * ·) h1
  rw [mul_add, mul_add, ← MeasureTheory.integral_const_mul, hM_eq] at hmul
  have hInt2 : ∫ s in Ioc 0 t,
      c₃ * (p.β * (I s ω - Iₑ) * (S s ω - Sₑ) +
        1 / 2 * p.σ₁ ^ 2 * Iₑ * S s ω ^ 2) ∂nnvolume =
      ∫ s in Ioc 0 t,
        ((2 * p.μ + p.γ) * (I s ω - Iₑ) * (S s ω - Sₑ) +
          (1 / 2 : ℝ) * c₃ * p.σ₁ ^ 2 * Iₑ * S s ω ^ 2) ∂nnvolume := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    dsimp only [c₃]; field_simp [p.hβ.ne']
  rwa [hInt2] at hmul

private lemma drift_upper_bound {p : ModelParams} {Sₑ Iₑ xₑ s i x : ℝ}
    (heq : IsInteriorEndemicEquilibrium p Sₑ Iₑ xₑ) (hsim : (s, i, x) ∈ invariantSimplex)
    (hc_lt : (1 / 2 : ℝ) * ((2 * p.μ + p.γ) / p.β) * p.σ₁ ^ 2 * Iₑ < p.μ)
    (hδ : p.δ < (1 / 4 : ℝ) * p.κ * p.sigmaSq) :
    let c : ℝ := (1 / 2 : ℝ) * ((2 * p.μ + p.γ) / p.β) * p.σ₁ ^ 2 * Iₑ
    let A : ℝ := p.μ - c
    let m : ℝ := min A (min (p.μ + p.γ) (p.μ * ((1 / 2 : ℝ) * p.κ * p.sigmaSq - 2 * p.δ)))
    let rhs : ℝ := (1 / m) * (p.μ ^ 2 * Sₑ ^ 2 / A +
      (1 / 2 : ℝ) * p.μ * p.κ * p.sigmaSq * xₑ * (1 - xₑ) + p.μ * xₑ + p.μ * Sₑ * (1 - Sₑ))
    (-p.μ * (s - Sₑ) ^ 2 - (p.μ + p.γ) * (i - Iₑ) ^ 2 -
        p.μ * ((1 / 2 : ℝ) * p.κ * p.sigmaSq - 2 * p.δ) * (x - xₑ) ^ 2 -
        p.μ * (s - Sₑ) * (x - xₑ) +
        (1 / 2 : ℝ) * ((2 * p.μ + p.γ) / p.β) * p.σ₁ ^ 2 * Iₑ * s ^ 2 +
        (1 / 2 : ℝ) * p.μ * p.κ * p.sigmaSq * xₑ * (1 - xₑ) ≤
      m * rhs - m * ((s - (p.μ / A) * Sₑ) ^ 2 + (i - Iₑ) ^ 2 + (x - xₑ) ^ 2)) := by
  intro c A m rhs
  have hSₑ_pos : 0 < Sₑ := heq.bounds.1
  have hxₑ : xₑ ∈ Set.Ioo (0 : ℝ) 1 := heq.2.1
  have hs01 := mem_invariantSimplex_iff.mp hsim
  have hs_le_one : s ≤ 1 := by linarith [hs01.2.1, hs01.2.2.1]
  have hA_pos : 0 < A := sub_pos.mpr hc_lt
  have hB_pos : 0 < p.μ * ((1 / 2 : ℝ) * p.κ * p.sigmaSq - 2 * p.δ) :=
    mul_pos p.hμ (by linarith)
  have hm_pos : 0 < m := lt_min hA_pos (lt_min (add_pos_of_pos_of_nonneg p.hμ p.hγ) hB_pos)
  have hbilin : -p.μ * (s - Sₑ) * (x - xₑ) ≤ p.μ * Sₑ + p.μ * xₑ := by
    have h1 : Sₑ * x ≤ Sₑ := mul_le_of_le_one_right hSₑ_pos.le hs01.2.2.2.2
    have h2 : s * xₑ ≤ xₑ := mul_le_of_le_one_left hxₑ.1.le hs_le_one
    have h3 : 0 ≤ s * x := mul_nonneg hs01.1 hs01.2.2.2.1
    have h4 : 0 ≤ Sₑ * xₑ := mul_nonneg hSₑ_pos.le hxₑ.1.le
    nlinarith [p.hμ]
  have hquad : -p.μ * (s - Sₑ) ^ 2 + c * s ^ 2 =
      -A * (s - (p.μ / A) * Sₑ) ^ 2 + p.μ ^ 2 * Sₑ ^ 2 / A - p.μ * Sₑ ^ 2 := by
    dsimp only [A] at hA_pos ⊢
    field_simp [hA_pos.ne']
    ring
  have hquad_le : m * ((s - (p.μ / A) * Sₑ) ^ 2 + (i - Iₑ) ^ 2 + (x - xₑ) ^ 2) ≤
      A * (s - (p.μ / A) * Sₑ) ^ 2 + (p.μ + p.γ) * (i - Iₑ) ^ 2 +
        p.μ * ((1 / 2 : ℝ) * p.κ * p.sigmaSq - 2 * p.δ) * (x - xₑ) ^ 2 := by
    have hm1 : m ≤ A := min_le_left _ _
    have hm2 : m ≤ p.μ + p.γ := (min_le_right _ _).trans (min_le_left _ _)
    have hm3 : m ≤ p.μ * ((1 / 2 : ℝ) * p.κ * p.sigmaSq - 2 * p.δ) :=
      (min_le_right _ _).trans (min_le_right _ _)
    nlinarith [sq_nonneg (s - (p.μ / A) * Sₑ), sq_nonneg (i - Iₑ), sq_nonneg (x - xₑ)]
  have hm_rhs : m * rhs = p.μ ^ 2 * Sₑ ^ 2 / A +
      (1 / 2 : ℝ) * p.μ * p.κ * p.sigmaSq * xₑ * (1 - xₑ) + p.μ * xₑ + p.μ * Sₑ * (1 - Sₑ) := by
    dsimp only [rhs]
    field_simp [hm_pos.ne']
  have hc_def : c = (1 / 2 : ℝ) * ((2 * p.μ + p.γ) / p.β) * p.σ₁ ^ 2 * Iₑ := rfl
  rw [← hc_def]
  linarith [show p.μ * Sₑ - p.μ * Sₑ ^ 2 = p.μ * Sₑ * (1 - Sₑ) by ring]

private lemma limsup_ereal_le_of_eventually_le_nnreal {u v : ℝ≥0 → ℝ} {a : ℝ}
    (hle : ∀ᶠ t : ℝ≥0 in atTop, u t ≤ v t) (hv : Tendsto v atTop (𝓝 a)) :
    Filter.limsup (fun t : ℝ≥0 ↦ ((u t : ℝ) : EReal)) atTop ≤ (a : EReal) :=
  (Filter.limsup_le_limsup (hle.mono fun _ ht ↦ EReal.coe_le_coe_iff.mpr ht)).trans_eq
    (EReal.tendsto_coe.mpr hv).limsup_eq

private lemma limsup_ereal_real_of_nnreal {f : ℝ → ℝ} {a : ℝ}
    (hlim : Filter.limsup (fun t : ℝ≥0 ↦ ((f (t : ℝ) : ℝ) : EReal)) atTop ≤ (a : EReal)) :
    Filter.limsup (fun t : ℝ ↦ ((f t : ℝ) : EReal)) atTop ≤ (a : EReal) := by
  have hcongr : Filter.limsup (fun t : ℝ ↦ ((f t : ℝ) : EReal)) atTop =
      Filter.limsup (fun t : ℝ ↦ ((f ((t.toNNReal : ℝ≥0) : ℝ) : ℝ) : EReal)) atTop :=
    limsup_congr ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by rw [Real.coe_toNNReal t ht])
  rw [hcongr]
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  have hev : ∀ᶠ t : ℝ in atTop, ((f ((t.toNNReal : ℝ≥0) : ℝ) : ℝ) : EReal) < b :=
    tendsto_real_toNNReal_atTop.eventually (Filter.eventually_lt_of_limsup_lt (hlim.trans_lt hb))
  exact Filter.limsup_le_of_le (by isBoundedDefault) (hev.mono fun _ h ↦ h.le)

end Helpers

/-! ### 3. Endemic Equilibrium `L²` Time-Average Fluctuation Theorems (`main_2.tex:659-715`) -/

section MainTheorems

/-- **Endemic equilibrium `L²` time-average fluctuation theorem (`main_2.tex:659-708`)**:
let `(S, I, x)` be a coupled stochastic SIR-replicator solution with interior trajectories and let
`(Sₑ, Iₑ, xₑ)` be an interior endemic equilibrium of `E₅` type (`xₑ ∈ (0, 1)`, `Iₑ > 0`).
If `(1 / 2) ((2μ + γ) / β) σ₁² Iₑ < μ` and `δ < (1 / 4) κ σ²`, then almost surely
$$\limsup_{t \to \infty} \frac{1}{t} \int_0^t \left[\left(S(u) - \frac{\mu}{\mu - c} S_e\right)^2
  + (I(u) - I_e)^2 + (x(u) - x_e)^2\right] du \le \frac{1}{m}\left[\frac{\mu^2 S_e^2}{\mu - c}
  + \frac{1}{2} \mu \kappa \sigma^2 x_e(1 - x_e) + \mu x_e + \mu S_e(1 - S_e)\right],$$
where `c = (1 / 2) ((2μ + γ) / β) σ₁² Iₑ` and
`m = min (μ - c) (min (μ + γ) (μ ((1 / 2) κ σ² - 2 δ))) > 0`. -/
theorem thm_endemic_fluctuation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    {p : ModelParams} {S I x : ℝ≥0 → Ω → ℝ}
    (hsol : IsCoupledSIRSolution ℱ P W₁ W₂ p S I x)
    (hint : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (S t ω, I t ω, x t ω) ∈ interiorSimplex)
    {Sₑ Iₑ xₑ : ℝ} (heq : IsInteriorEndemicEquilibrium p Sₑ Iₑ xₑ)
    (hc_lt : (1 / 2 : ℝ) * ((2 * p.μ + p.γ) / p.β) * p.σ₁ ^ 2 * Iₑ < p.μ)
    (hδ : p.δ < (1 / 4 : ℝ) * p.κ * p.sigmaSq) :
    let c : ℝ := (1 / 2 : ℝ) * ((2 * p.μ + p.γ) / p.β) * p.σ₁ ^ 2 * Iₑ
    let m : ℝ := min (p.μ - c) (min (p.μ + p.γ) (p.μ * ((1 / 2 : ℝ) * p.κ * p.sigmaSq - 2 * p.δ)))
    let rhs : ℝ := (1 / m) * (p.μ ^ 2 * Sₑ ^ 2 / (p.μ - c) +
      (1 / 2 : ℝ) * p.μ * p.κ * p.sigmaSq * xₑ * (1 - xₑ) + p.μ * xₑ + p.μ * Sₑ * (1 - Sₑ))
    0 < m ∧
    ∀ᵐ ω ∂P, Filter.limsup (fun t : ℝ ↦ ((timeAvg (fun s ↦
      (S s.toNNReal ω - (p.μ / (p.μ - c)) * Sₑ) ^ 2 +
        (I s.toNNReal ω - Iₑ) ^ 2 + (x s.toNNReal ω - xₑ) ^ 2) t : ℝ) : EReal)) atTop ≤
      (rhs : EReal) := by
  intro c m rhs
  have hA_pos : 0 < p.μ - c := sub_pos.mpr hc_lt
  have hB_pos : 0 < p.μ * ((1 / 2 : ℝ) * p.κ * p.sigmaSq - 2 * p.δ) :=
    mul_pos p.hμ (by linarith)
  have hm_pos : 0 < m := lt_min hA_pos (lt_min (add_pos_of_pos_of_nonneg p.hμ p.hγ) hB_pos)
  have hI_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < I t ω :=
    hint.mono fun ω hω t ↦ (mem_interiorSimplex_iff.mp (hω t)).2.1
  have hx_in : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, x t ω ∈ Set.Ioo (0 : ℝ) 1 :=
    hint.mono fun ω hω t ↦ ⟨(mem_interiorSimplex_iff.mp (hω t)).2.2.1,
      (mem_interiorSimplex_iff.mp (hω t)).2.2.2⟩
  obtain ⟨hV₁_eq, hM₂_zero⟩ := ae_lyapunovV₁_ito_eq hsol hx_in heq
  have hV₂_eq := ae_lyapunovV₂_ito_eq hsol heq
  obtain ⟨hV₃_eq, hM₁_zero⟩ := ae_lyapunovV₃_ito_eq hsol hI_pos heq
  let c₃ : ℝ := (2 * p.μ + p.γ) / p.β
  let M₁ : ℝ≥0 → Ω → ℝ := fun t ω ↦ hsol.hW₁.localItoIntegral
    (fun s ω' ↦ c₃ * p.σ₁ * max 0 (min 1 (S s ω')) * (max 0 (min 1 (I s ω')) - Iₑ)) t ω
  let M₂ : ℝ≥0 → Ω → ℝ := fun t ω ↦ hsol.hW₂.localItoIntegral
    (fun s ω' ↦ p.μ * Real.sqrt p.sigmaSq * (max 0 (min 1 (x s ω')) - xₑ)) t ω
  let g : Ω → ℝ≥0 → ℝ := fun ω s ↦
    (S s ω - (p.μ / (p.μ - c)) * Sₑ) ^ 2 + (I s ω - Iₑ) ^ 2 + (x s ω - xₑ) ^ 2
  refine ⟨hm_pos, ?_⟩
  filter_upwards [hV₁_eq, hV₂_eq, hV₃_eq, hM₁_zero, hM₂_zero, hint,
    hsol.hS_ito.ae_continuous_X, hsol.hI_ito.ae_continuous_X, hsol.hx_ito.ae_continuous_X]
    with ω h1 h2 h3 hM1 hM2 hintω hcS hcI hcx
  have hg_cont : Continuous (g ω) :=
    (((hcS.sub continuous_const).pow 2).add ((hcI.sub continuous_const).pow 2)).add
      ((hcx.sub continuous_const).pow 2)
  have hV_nonneg : ∀ t : ℝ≥0, 0 ≤ lyapunovV p Sₑ Iₑ xₑ (S t ω) (I t ω) (x t ω) := fun t ↦ by
    have ht := mem_interiorSimplex_iff.mp (hintω t)
    exact lyapunovV_nonneg p heq.1 heq.2.1 ht.2.1 ⟨ht.2.2.1, ht.2.2.2⟩
  have h_ev : ∀ᶠ t : ℝ≥0 in atTop,
      timeAvg (fun s ↦ g ω s.toNNReal) (t : ℝ) ≤
        rhs + (lyapunovV p Sₑ Iₑ xₑ (S 0 ω) (I 0 ω) (x 0 ω) + M₁ t ω + M₂ t ω) / (m * (t : ℝ)) := by
    refine (eventually_ge_atTop (1 : ℝ≥0)).mono fun t ht ↦ ?_
    have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le zero_lt_one (by exact_mod_cast ht)
    have hV_sum : lyapunovV p Sₑ Iₑ xₑ (S t ω) (I t ω) (x t ω) =
        lyapunovV p Sₑ Iₑ xₑ (S 0 ω) (I 0 ω) (x 0 ω) +
          (∫ s in Ioc 0 t,
            (-p.μ * (S s ω - Sₑ) ^ 2 - (p.μ + p.γ) * (I s ω - Iₑ) ^ 2 -
              p.μ * ((1 / 2 : ℝ) * p.κ * p.sigmaSq - 2 * p.δ) * (x s ω - xₑ) ^ 2 -
              p.μ * (S s ω - Sₑ) * (x s ω - xₑ) +
              (1 / 2 : ℝ) * c₃ * p.σ₁ ^ 2 * Iₑ * (S s ω) ^ 2 +
              (1 / 2 : ℝ) * p.μ * p.κ * p.sigmaSq * xₑ * (1 - xₑ)) ∂nnvolume) +
          M₁ t ω + M₂ t ω := by
      let d₁ : ℝ≥0 → ℝ := fun s ↦ p.μ * (x s ω - xₑ) * (I s ω - Iₑ) -
        p.μ * ((1 / 2 : ℝ) * p.κ * p.sigmaSq - 2 * p.δ) * (x s ω - xₑ) ^ 2 +
        (1 / 2 : ℝ) * p.μ * p.κ * p.sigmaSq * xₑ * (1 - xₑ)
      let d₂ : ℝ≥0 → ℝ := fun s ↦ -p.μ * (S s ω - Sₑ) ^ 2 - (p.μ + p.γ) * (I s ω - Iₑ) ^ 2 -
        p.μ * (S s ω - Sₑ) * (x s ω - xₑ) -
        (2 * p.μ + p.γ) * (I s ω - Iₑ) * (S s ω - Sₑ) -
        p.μ * (x s ω - xₑ) * (I s ω - Iₑ)
      let d₃ : ℝ≥0 → ℝ := fun s ↦ (2 * p.μ + p.γ) * (I s ω - Iₑ) * (S s ω - Sₑ) +
        (1 / 2 : ℝ) * c₃ * p.σ₁ ^ 2 * Iₑ * (S s ω) ^ 2
      have hd₁_cont : Continuous d₁ :=
        (((hcx.sub continuous_const).const_mul p.μ).mul (hcI.sub continuous_const)).sub
          (((hcx.sub continuous_const).pow 2).const_mul _) |>.add continuous_const
      have hd₂_cont : Continuous d₂ :=
        ((((((hcS.sub continuous_const).pow 2).const_mul (-p.μ)).sub
          (((hcI.sub continuous_const).pow 2).const_mul (p.μ + p.γ))).sub
          (((hcS.sub continuous_const).const_mul p.μ).mul (hcx.sub continuous_const))).sub
          (((hcI.sub continuous_const).const_mul (2 * p.μ + p.γ)).mul
            (hcS.sub continuous_const))).sub
          (((hcx.sub continuous_const).const_mul p.μ).mul (hcI.sub continuous_const))
      have hd₃_cont : Continuous d₃ :=
        (((hcI.sub continuous_const).const_mul (2 * p.μ + p.γ)).mul
          (hcS.sub continuous_const)).add (((hcS.pow 2)).const_mul _)
      have hint12 : IntegrableOn (fun s ↦ d₁ s + d₂ s) (Ioc 0 t) nnvolume :=
        (integrableOn_Ioc_nnvolume_of_continuous hd₁_cont t).add
          (integrableOn_Ioc_nnvolume_of_continuous hd₂_cont t)
      have hadd12 : ∫ s in Ioc 0 t, (d₁ s + d₂ s) ∂nnvolume =
          (∫ s in Ioc 0 t, d₁ s ∂nnvolume) + ∫ s in Ioc 0 t, d₂ s ∂nnvolume :=
        integral_add (integrableOn_Ioc_nnvolume_of_continuous hd₁_cont t)
          (integrableOn_Ioc_nnvolume_of_continuous hd₂_cont t)
      have hadd123 : ∫ s in Ioc 0 t, (d₁ s + d₂ s + d₃ s) ∂nnvolume =
          (∫ s in Ioc 0 t, d₁ s ∂nnvolume) + (∫ s in Ioc 0 t, d₂ s ∂nnvolume) +
            ∫ s in Ioc 0 t, d₃ s ∂nnvolume := by
        rw [integral_add hint12 (integrableOn_Ioc_nnvolume_of_continuous hd₃_cont t), hadd12]
      have hcongr : ∫ s in Ioc 0 t, (d₁ s + d₂ s + d₃ s) ∂nnvolume =
          ∫ s in Ioc 0 t,
            (-p.μ * (S s ω - Sₑ) ^ 2 - (p.μ + p.γ) * (I s ω - Iₑ) ^ 2 -
              p.μ * ((1 / 2 : ℝ) * p.κ * p.sigmaSq - 2 * p.δ) * (x s ω - xₑ) ^ 2 -
              p.μ * (S s ω - Sₑ) * (x s ω - xₑ) +
              (1 / 2 : ℝ) * c₃ * p.σ₁ ^ 2 * Iₑ * (S s ω) ^ 2 +
              (1 / 2 : ℝ) * p.μ * p.κ * p.sigmaSq * xₑ * (1 - xₑ)) ∂nnvolume :=
        setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by dsimp only [d₁, d₂, d₃]; ring
      rw [lyapunovV_def, lyapunovV_def, h1 t, h2 t, h3 t, ← hcongr, hadd123]
      dsimp only [M₁, M₂, c₃]
      ring
    let lhsDrift : ℝ≥0 → ℝ := fun s ↦
      -p.μ * (S s ω - Sₑ) ^ 2 - (p.μ + p.γ) * (I s ω - Iₑ) ^ 2 -
        p.μ * ((1 / 2 : ℝ) * p.κ * p.sigmaSq - 2 * p.δ) * (x s ω - xₑ) ^ 2 -
        p.μ * (S s ω - Sₑ) * (x s ω - xₑ) +
        (1 / 2 : ℝ) * c₃ * p.σ₁ ^ 2 * Iₑ * (S s ω) ^ 2 +
        (1 / 2 : ℝ) * p.μ * p.κ * p.sigmaSq * xₑ * (1 - xₑ)
    let rhsDrift : ℝ≥0 → ℝ := fun s ↦ m * rhs - m * g ω s
    have hlhs_cont : Continuous lhsDrift :=
      ((((((hcS.sub continuous_const).pow 2).const_mul (-p.μ)).sub
        (((hcI.sub continuous_const).pow 2).const_mul (p.μ + p.γ))).sub
        (((hcx.sub continuous_const).pow 2).const_mul _)).sub
        (((hcS.sub continuous_const).const_mul p.μ).mul (hcx.sub continuous_const))).add
        ((hcS.pow 2).const_mul _) |>.add continuous_const
    have hrhs_cont : Continuous rhsDrift := continuous_const.sub (hg_cont.const_mul m)
    have hInt_mono : ∫ s in Ioc 0 t, lhsDrift s ∂nnvolume ≤
        ∫ s in Ioc 0 t, rhsDrift s ∂nnvolume :=
      setIntegral_mono_on (integrableOn_Ioc_nnvolume_of_continuous hlhs_cont t)
        (integrableOn_Ioc_nnvolume_of_continuous hrhs_cont t) measurableSet_Ioc fun s _ ↦
        drift_upper_bound heq (mem_interiorSimplex_iff.mp (hintω s)).1 hc_lt hδ
    have hInt_rhs : ∫ s in Ioc 0 t, rhsDrift s ∂nnvolume =
        (t : ℝ) * (m * rhs) - m * ∫ s in (0 : ℝ)..(t : ℝ), g ω s.toNNReal := by
      rw [integral_sub (integrableOn_Ioc_nnvolume_of_continuous continuous_const t)
          (integrableOn_Ioc_nnvolume_of_continuous (hg_cont.const_mul m) t),
        setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
        ENNReal.coe_toReal, MeasureTheory.integral_const_mul,
        integral_Ioc_nnvolume_eq_intervalIntegral]
    have hV0 := hV_nonneg t
    have h_ineq : m * ∫ s in (0 : ℝ)..(t : ℝ), g ω s.toNNReal ≤
        (t : ℝ) * (m * rhs) +
          (lyapunovV p Sₑ Iₑ xₑ (S 0 ω) (I 0 ω) (x 0 ω) + M₁ t ω + M₂ t ω) := by
      linarith [hV_sum, hInt_mono, hInt_rhs]
    have hmt_pos : 0 < m * (t : ℝ) := mul_pos hm_pos ht_pos
    have hdiv := div_le_div_of_nonneg_right h_ineq hmt_pos.le
    have h_lhs_eq : (m * ∫ s in (0 : ℝ)..(t : ℝ), g ω s.toNNReal) / (m * (t : ℝ)) =
        timeAvg (fun s ↦ g ω s.toNNReal) (t : ℝ) := by
      rw [timeAvg_def]
      field_simp [hm_pos.ne', ht_pos.ne']
    have h_rhs_eq : ((t : ℝ) * (m * rhs) +
        (lyapunovV p Sₑ Iₑ xₑ (S 0 ω) (I 0 ω) (x 0 ω) + M₁ t ω + M₂ t ω)) / (m * (t : ℝ)) =
        rhs + (lyapunovV p Sₑ Iₑ xₑ (S 0 ω) (I 0 ω) (x 0 ω) + M₁ t ω + M₂ t ω) / (m * (t : ℝ)) := by
      field_simp [hm_pos.ne', ht_pos.ne']
    linarith
  have h_tendsto : Tendsto (fun t : ℝ≥0 ↦
      rhs + (lyapunovV p Sₑ Iₑ xₑ (S 0 ω) (I 0 ω) (x 0 ω) + M₁ t ω + M₂ t ω) / (m * (t : ℝ)))
      atTop (𝓝 rhs) := by
    have hV0_lim : Tendsto (fun t : ℝ≥0 ↦
        (lyapunovV p Sₑ Iₑ xₑ (S 0 ω) (I 0 ω) (x 0 ω) / m) / (t : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_nnreal_coe_atTop
    have hM1_lim : Tendsto (fun t : ℝ≥0 ↦ (M₁ t ω / (t : ℝ)) / m) atTop (𝓝 0) := by
      simpa using hM1.div_const m
    have hM2_lim : Tendsto (fun t : ℝ≥0 ↦ (M₂ t ω / (t : ℝ)) / m) atTop (𝓝 0) := by
      simpa using hM2.div_const m
    have hsum_zero : Tendsto (fun t : ℝ≥0 ↦
        (lyapunovV p Sₑ Iₑ xₑ (S 0 ω) (I 0 ω) (x 0 ω) + M₁ t ω + M₂ t ω) / (m * (t : ℝ)))
        atTop (𝓝 0) := by
      have h1 := (hV0_lim.add hM1_lim).add hM2_lim
      rw [zero_add, add_zero] at h1
      exact h1.congr fun t ↦ by ring
    simpa using tendsto_const_nhds.add hsum_zero
  exact limsup_ereal_real_of_nnreal (limsup_ereal_le_of_eventually_le_nnreal h_ev h_tendsto)

/-- **Specialization of `thm_endemic_fluctuation` to `equilibriumE₅ p`** (`main_2.tex:659-708`):
when `1 < p.R₀`, `(p.δ, p.ω) ∈ region5₁ p ∪ region5₂ p`, `p.δ < (1 / 4) * p.κ * p.sigmaSq`, and
`(1 / 2) ((2μ + γ) / β) σ₁² Iₑ < μ` with `(Sₑ, Iₑ, xₑ) = equilibriumE₅ p`, the `L²` time-average
fluctuation bound holds around `equilibriumE₅ p`. -/
theorem thm_endemic_fluctuation_equilibriumE₅ {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    {p : ModelParams} {S I x : ℝ≥0 → Ω → ℝ}
    (hsol : IsCoupledSIRSolution ℱ P W₁ W₂ p S I x)
    (hint : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (S t ω, I t ω, x t ω) ∈ interiorSimplex)
    (hR₀ : 1 < p.R₀) (hreg : (p.δ, p.ω) ∈ region5₁ p ∪ region5₂ p)
    (hc_lt : (1 / 2 : ℝ) * ((2 * p.μ + p.γ) / p.β) * p.σ₁ ^ 2 * (equilibriumE₅ p).2.1 < p.μ)
    (hδ : p.δ < (1 / 4 : ℝ) * p.κ * p.sigmaSq) :
    let Sₑ : ℝ := (equilibriumE₅ p).1
    let Iₑ : ℝ := (equilibriumE₅ p).2.1
    let xₑ : ℝ := (equilibriumE₅ p).2.2
    let c : ℝ := (1 / 2 : ℝ) * ((2 * p.μ + p.γ) / p.β) * p.σ₁ ^ 2 * Iₑ
    let m : ℝ := min (p.μ - c) (min (p.μ + p.γ) (p.μ * ((1 / 2 : ℝ) * p.κ * p.sigmaSq - 2 * p.δ)))
    let rhs : ℝ := (1 / m) * (p.μ ^ 2 * Sₑ ^ 2 / (p.μ - c) +
      (1 / 2 : ℝ) * p.μ * p.κ * p.sigmaSq * xₑ * (1 - xₑ) + p.μ * xₑ + p.μ * Sₑ * (1 - Sₑ))
    0 < m ∧
    ∀ᵐ ω ∂P, Filter.limsup (fun t : ℝ ↦ ((timeAvg (fun s ↦
      (S s.toNNReal ω - (p.μ / (p.μ - c)) * Sₑ) ^ 2 +
        (I s.toNNReal ω - Iₑ) ^ 2 + (x s.toNNReal ω - xₑ) ^ 2) t : ℝ) : EReal)) atTop ≤
      (rhs : EReal) :=
  thm_endemic_fluctuation hsol hint
    (isInteriorEndemicEquilibrium_equilibriumE₅ p hR₀ hreg hδ) hc_lt hδ

/-- **Zero disease-transmission noise corollary (`main_2.tex:710-715`)**:
when `σ₁ = 0` (`σ₁² = 0`) and `δ < (1 / 4) κ σ²`, for any interior endemic equilibrium
`(Sₑ, Iₑ, xₑ)` of `E₅` type, almost surely
$$\limsup_{t \to \infty} \frac{1}{t} \int_0^t \left[(S(u) - S_e)^2 + (I(u) - I_e)^2 +
  (x(u) - x_e)^2\right] du \le \frac{1}{\min(1,\, \frac{1}{2}\kappa\sigma^2 - 2\delta)}
  \left[\frac{1}{2}\kappa\sigma^2 x_e(1 - x_e) + x_e + S_e\right].$$ -/
theorem thm_endemic_fluctuation_sigma1_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    {p : ModelParams} {S I x : ℝ≥0 → Ω → ℝ}
    (hsol : IsCoupledSIRSolution ℱ P W₁ W₂ p S I x)
    (hint : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (S t ω, I t ω, x t ω) ∈ interiorSimplex)
    {Sₑ Iₑ xₑ : ℝ} (heq : IsInteriorEndemicEquilibrium p Sₑ Iₑ xₑ)
    (hσ₁ : p.σ₁ = 0) (hδ : p.δ < (1 / 4 : ℝ) * p.κ * p.sigmaSq) :
    let m₀ : ℝ := min 1 ((1 / 2 : ℝ) * p.κ * p.sigmaSq - 2 * p.δ)
    let rhs₀ : ℝ := (1 / m₀) * ((1 / 2 : ℝ) * p.κ * p.sigmaSq * xₑ * (1 - xₑ) + xₑ + Sₑ)
    0 < m₀ ∧
    ∀ᵐ ω ∂P, Filter.limsup (fun t : ℝ ↦ ((timeAvg (fun s ↦
      (S s.toNNReal ω - Sₑ) ^ 2 + (I s.toNNReal ω - Iₑ) ^ 2 + (x s.toNNReal ω - xₑ) ^ 2) t : ℝ) :
        EReal)) atTop ≤ (rhs₀ : EReal) := by
  intro m₀ rhs₀
  have hc_lt : (1 / 2 : ℝ) * ((2 * p.μ + p.γ) / p.β) * p.σ₁ ^ 2 * Iₑ < p.μ := by
    rw [hσ₁]; simpa using p.hμ
  obtain ⟨hm_pos, hae⟩ := thm_endemic_fluctuation hsol hint heq hc_lt hδ
  have hm₀_pos : 0 < m₀ := lt_min zero_lt_one (by linarith)
  have hm_eq : min (p.μ - (1 / 2 : ℝ) * ((2 * p.μ + p.γ) / p.β) * p.σ₁ ^ 2 * Iₑ)
      (min (p.μ + p.γ) (p.μ * ((1 / 2 : ℝ) * p.κ * p.sigmaSq - 2 * p.δ))) = p.μ * m₀ := by
    have hzero : (1 / 2 : ℝ) * ((2 * p.μ + p.γ) / p.β) * p.σ₁ ^ 2 * Iₑ = 0 := by
      rw [hσ₁]; ring
    rw [hzero, sub_zero]
    have hmin1 : min (p.μ + p.γ) (p.μ * ((1 / 2 : ℝ) * p.κ * p.sigmaSq - 2 * p.δ)) ≤
        p.μ * ((1 / 2 : ℝ) * p.κ * p.sigmaSq - 2 * p.δ) := min_le_right _ _
    have hmin2 : min p.μ (min (p.μ + p.γ) (p.μ * ((1 / 2 : ℝ) * p.κ * p.sigmaSq - 2 * p.δ))) =
        min p.μ (p.μ * ((1 / 2 : ℝ) * p.κ * p.sigmaSq - 2 * p.δ)) := by
      apply le_antisymm
      · exact le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_right _ _))
      · exact le_min (min_le_left _ _)
          (le_min ((min_le_left _ _).trans (le_add_of_nonneg_right p.hγ)) (min_le_right _ _))
    rw [hmin2]
    dsimp only [m₀]
    rw [mul_min_of_nonneg _ _ p.hμ.le, mul_one]
  have hshift : (p.μ / (p.μ - (1 / 2 : ℝ) * ((2 * p.μ + p.γ) / p.β) * p.σ₁ ^ 2 * Iₑ)) * Sₑ =
      Sₑ := by
    rw [hσ₁]; simp [div_self p.hμ.ne']
  have hrhs_eq : (1 / min (p.μ - (1 / 2 : ℝ) * ((2 * p.μ + p.γ) / p.β) * p.σ₁ ^ 2 * Iₑ)
        (min (p.μ + p.γ) (p.μ * ((1 / 2 : ℝ) * p.κ * p.sigmaSq - 2 * p.δ)))) *
      (p.μ ^ 2 * Sₑ ^ 2 / (p.μ - (1 / 2 : ℝ) * ((2 * p.μ + p.γ) / p.β) * p.σ₁ ^ 2 * Iₑ) +
        (1 / 2 : ℝ) * p.μ * p.κ * p.sigmaSq * xₑ * (1 - xₑ) + p.μ * xₑ + p.μ * Sₑ * (1 - Sₑ)) =
      rhs₀ := by
    rw [hm_eq, hσ₁]
    dsimp only [rhs₀]
    field_simp [p.hμ.ne', hm₀_pos.ne']
    ring
  refine ⟨hm₀_pos, hae.mono fun ω hω ↦ ?_⟩
  rw [hrhs_eq] at hω
  simpa only [hshift] using hω

/-- **Non-vacuous witness for `thm_endemic_fluctuation` and `thm_endemic_fluctuation_sigma1_zero`**:
on a nontrivial probability space, there exist parameters `p` (`σ₁ = 0`, `δ < (1 / 4) κ σ²`), an
interior endemic equilibrium `(Sₑ, Iₑ, xₑ) ∈ interiorSimplex`, and a coupled SIR-replicator
solution `(S, I, x)` remaining in `interiorSimplex` everywhere and satisfying all hypotheses of
`thm_endemic_fluctuation` and `thm_endemic_fluctuation_sigma1_zero`. -/
theorem exists_thm_endemic_fluctuation_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (W₁ W₂ : ℝ≥0 → Ω → ℝ) (p : ModelParams) (S I x : ℝ≥0 → Ω → ℝ) (Sₑ Iₑ xₑ : ℝ),
      Nontrivial Ω ∧
      (Sₑ, Iₑ, xₑ) ∈ interiorSimplex ∧
      IsCoupledSIRSolution ℱ P W₁ W₂ p S I x ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (S t ω, I t ω, x t ω) ∈ interiorSimplex) ∧
      IsInteriorEndemicEquilibrium p Sₑ Iₑ xₑ ∧
      (1 / 2 : ℝ) * ((2 * p.μ + p.γ) / p.β) * p.σ₁ ^ 2 * Iₑ < p.μ ∧
      p.δ < (1 / 4 : ℝ) * p.κ * p.sigmaSq ∧
      p.σ₁ = 0 := by
  obtain ⟨Ω, mΩ, P, hP, ℱ, W, hW, hNontriv, hItoSq, _⟩ := exists_isItoProcess_brownian_sq
  let p : ModelParams :=
    { μ := 1, β := 16, γ := 1, κ := 1, ω := 0, δ := -1, σ₁ := 0, σ₂ := 0, σ₃ := 0,
      hμ := by norm_num, hβ := by norm_num, hγ := by norm_num, hκ := by norm_num,
      hσ₁ := by norm_num, hσ₂ := by norm_num, hσ₃ := by norm_num }
  let Sₑ : ℝ := 1 / 8
  let Iₑ : ℝ := 3 / 20
  let xₑ : ℝ := 23 / 40
  let S : ℝ≥0 → Ω → ℝ := fun _ _ ↦ Sₑ
  let I : ℝ≥0 → Ω → ℝ := fun _ _ ↦ Iₑ
  let x : ℝ≥0 → Ω → ℝ := fun _ _ ↦ xₑ
  have hcW := hItoSq.ae_continuous_W
  have hint_pt : (Sₑ, Iₑ, xₑ) ∈ interiorSimplex := by
    simp only [Sₑ, Iₑ, xₑ, mem_interiorSimplex_iff, mem_invariantSimplex_iff]; norm_num
  have hdS : (fun t ω ↦ p.sirDriftS (S t ω) (I t ω) (x t ω)) = 0 := by
    ext t ω; simp [p, S, I, x, Sₑ, Iₑ, xₑ, ModelParams.sirDriftS_def]; norm_num
  have hdI : (fun t ω ↦ p.sirDriftI (S t ω) (I t ω) (x t ω)) = 0 := by
    ext t ω; simp [p, S, I, x, Sₑ, Iₑ, xₑ, ModelParams.sirDriftI_def]; norm_num
  have hdX : (fun t ω ↦ p.sirDriftX (S t ω) (I t ω) (x t ω)) = 0 := by
    ext t ω; simp [p, S, I, x, Sₑ, Iₑ, xₑ, ModelParams.sirDriftX_def]; norm_num
  have hsS : (fun t ω ↦ p.sirDiffS (S t ω) (I t ω) (x t ω)) = 0 := by
    ext t ω; simp [p, S, I, x, ModelParams.sirDiffS_def]
  have hsI : (fun t ω ↦ p.sirDiffI (S t ω) (I t ω) (x t ω)) = 0 := by
    ext t ω; simp [p, S, I, x, ModelParams.sirDiffI_def]
  have hsX : (fun t ω ↦ p.sirDiffX (S t ω) (I t ω) (x t ω)) = 0 := by
    ext t ω; simp [p, S, I, x, ModelParams.sirDiffX_def]
  have hsol : IsCoupledSIRSolution ℱ P W W p S I x :=
    { hW₁ := hW, hW₂ := hW, hW₁_cont := hcW, hW₂_cont := hcW,
      hS_ito := by rw [hdS, hsS]; exact IsItoProcess.const hW hcW stronglyMeasurable_const,
      hI_ito := by rw [hdI, hsI]; exact IsItoProcess.const hW hcW stronglyMeasurable_const,
      hx_ito := by rw [hdX, hsX]; exact IsItoProcess.const hW hcW stronglyMeasurable_const,
      ae_in_simplex := .of_forall fun _ _ ↦ hint_pt.1 }
  have heq : IsInteriorEndemicEquilibrium p Sₑ Iₑ xₑ := by
    rw [isInteriorEndemicEquilibrium_iff]
    refine ⟨by norm_num [Iₑ], ⟨by norm_num [xₑ], by norm_num [xₑ]⟩, ?_, ?_, ?_⟩
    · simp only [p, Sₑ, Iₑ, xₑ, ModelParams.sirDriftS_def]; norm_num
    · simp only [p, Sₑ, Iₑ, xₑ, ModelParams.sirDriftI_def]; norm_num
    · simp only [p, Sₑ, Iₑ, xₑ, ModelParams.sirDriftX_def]; norm_num
  refine ⟨Ω, mΩ, P, hP, ℱ, W, W, p, S, I, x, Sₑ, Iₑ, xₑ, hNontriv, hint_pt, hsol,
    .of_forall fun _ _ ↦ hint_pt, heq, ?_, ?_, rfl⟩
  · simp only [p]; norm_num
  · simp only [p, ModelParams.sigmaSq_def]; norm_num

/-- **Positive-noise parameter witness for `thm_endemic_fluctuation_equilibriumE₅`**:
there exist parameters `p` with strictly positive `δ, ω, σ₁, σ₂, σ₃ > 0` satisfying `1 < p.R₀`,
`(p.δ, p.ω) ∈ region5₁ p`, `(1 / 2) ((2 μ + γ) / β) σ₁² (equilibriumE₅ p).2.1 < μ`,
`δ < (1 / 4) κ σ²`, and `equilibriumE₅ p ∈ interiorSimplex`. -/
theorem exists_thm_endemic_fluctuation_equilibriumE₅_params_witness :
    ∃ p : ModelParams,
      0 < p.δ ∧ 0 < p.ω ∧ 0 < p.σ₁ ∧ 0 < p.σ₂ ∧ 0 < p.σ₃ ∧
      1 < p.R₀ ∧
      (p.δ, p.ω) ∈ region5₁ p ∧
      (1 / 2 : ℝ) * ((2 * p.μ + p.γ) / p.β) * p.σ₁ ^ 2 * (equilibriumE₅ p).2.1 < p.μ ∧
      p.δ < (1 / 4 : ℝ) * p.κ * p.sigmaSq ∧
      equilibriumE₅ p ∈ interiorSimplex := by
  let p : ModelParams :=
    { μ := 1, β := 16, γ := 1, κ := 4, ω := 1, δ := 1 / 2, σ₁ := 1, σ₂ := 1, σ₃ := 1,
      hμ := by norm_num, hβ := by norm_num, hγ := by norm_num, hκ := by norm_num,
      hσ₁ := by norm_num, hσ₂ := by norm_num, hσ₃ := by norm_num }
  have hR₀ : 1 < p.R₀ := by simp [p, ModelParams.R₀_def]; norm_num
  have hreg : (p.δ, p.ω) ∈ region5₁ p := by
    rw [mem_region5₁_iff]
    simp only [p, ModelParams.R₀_def]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hc_lt : (1 / 2 : ℝ) * ((2 * p.μ + p.γ) / p.β) * p.σ₁ ^ 2 * (equilibriumE₅ p).2.1 < p.μ := by
    simp only [p, equilibriumE₅_def, x₅_def, ModelParams.R₀_def]
    norm_num
  have hδ : p.δ < (1 / 4 : ℝ) * p.κ * p.sigmaSq := by
    simp only [p, ModelParams.sigmaSq_def]; norm_num
  have hint : equilibriumE₅ p ∈ interiorSimplex := by
    simp only [p, equilibriumE₅_def, x₅_def, ModelParams.R₀_def,
      mem_interiorSimplex_iff, mem_invariantSimplex_iff]
    norm_num
  exact ⟨p, by norm_num [p], by norm_num [p], by norm_num [p], by norm_num [p], by norm_num [p],
    hR₀, hreg, hc_lt, hδ, hint⟩

end MainTheorems

end Papers.arxiv_2411_05369

end
end
