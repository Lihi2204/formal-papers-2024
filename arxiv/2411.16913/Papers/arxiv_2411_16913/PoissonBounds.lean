module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitri Finkelshtein, Anatoliy Malyarenko,
   Yuliya Mishura, Kostiantyn Ralchenko, "Entropies of the Poisson distribution as functions of
   intensity: "normal" and "anomalous" behavior", arXiv:2411.16913,
   https://arxiv.org/abs/2411.16913. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import Papers.arxiv_2411_16913.PoissonBasic
public import Papers.arxiv_2411_16913.PoissonGammaRatio

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Lower and Upper Bounds for Entropies of the Poisson Distribution

Mittag-Leffler comparison bounds for `poissonPsi`, auxiliary bound functions (`boundsH`,
`entropyLowerBound`, `shannonUpperBound`, `renyiUpperBound`), logarithmic lower bounds and explicit
upper bounds for Poisson entropies, and resolution of the `boundsH` positivity range and the
Tsallis/Sharma--Mittal lower bounds for exponents above `1` in `arXiv:2411.16913v1`. All results
are proved under standard Lean axioms.

## Main declarations
- `poissonPsi_lt_estC1_mul_mittagLefflerOne`, `estC2_mul_mittagLefflerOne_lt_poissonPsi`.
- `boundsH`, `entropyLowerBound`, `shannonUpperBound`, `renyiUpperBoundLtOne`,
  `renyiUpperBoundGtOne`, `renyiUpperBound`.
- `boundsH_one_tenth_neg`, `disprove_boundsH_pos_on_Ioi_zero`, `boundsH_pos_iff`,
  `boundsH_pos_of_one_fifth_le`, `boundsH_pos_of_one_lt`.
- `poissonMode_lt_inv_sqrt_mul_exp_boundsH`, `entropyLowerBound_lt_poissonShannonEntropy`,
  `entropyLowerBound_le_poissonShannonEntropy`, `entropyLowerBound_lt_poissonRenyiEntropy`,
  `entropyLowerBound_le_poissonRenyiEntropy`, `entropyLowerBound_lt_poissonGenRenyiOne`,
  `entropyLowerBound_le_poissonGenRenyiOne`, `entropyLowerBound_lt_poissonGenRenyiTwo`,
  `entropyLowerBound_le_poissonGenRenyiTwo`.
- `poissonShannonEntropy_lt_shannonUpperBound`, `poissonShannonEntropy_le_shannonUpperBound`,
  `poissonRenyiEntropy_lt_renyiUpperBoundLtOne`, `poissonRenyiEntropy_lt_renyiUpperBoundGtOne`,
  `poissonRenyiEntropy_lt_renyiUpperBound`.
- `poissonTsallisEntropy_gt_repaired_of_lt_one`, `poissonTsallisEntropy_gt_literal_of_lt_one`,
  `poissonTsallisEntropy_gt_repaired_of_one_lt`,
  `disprove_poissonTsallisEntropy_literal_lower_bound`,
  `poissonSharmaMittalEntropy_gt_repaired_of_lt_one`,
  `poissonSharmaMittalEntropy_gt_literal_of_lt_one`,
  `poissonSharmaMittalEntropy_gt_repaired_of_one_lt`,
  `disprove_poissonSharmaMittalEntropy_literal_lower_bound`.

## Source correspondence
In `entropies.tex`:
- `\label{le:estforpsi}`:
  `poissonPsi_lt_estC1_mul_mittagLefflerOne`, `estC2_mul_mittagLefflerOne_lt_poissonPsi`.
- `\label{sec:bounds}`: all definitions and
  lower/upper bound theorems above.

## Formalization Notes
- In `\label{eq:defh}` (`entropies.tex`), `h(λ) > 0` is stated for
  all `λ > 0`, whereas `h(1 / 10) = (1 / 2) log 2 - 5 / 11 < 0` (`boundsH_one_tenth_neg`,
  `disprove_boundsH_pos_on_Ioi_zero`). On `(0, ∞)`, `h(λ) > 0 ↔ (2 / log 2 - 1) / 12 < λ`, which
  holds for all `λ ≥ 1 / 5` and `λ > 1` (`boundsH_pos_iff`, `boundsH_pos_of_one_fifth_le`,
  `boundsH_pos_of_one_lt`).
- In `\label{sec:bounds}` (items 4 and 5), replacing `(2 π ⌊λ⌋)^{(1 - α) / 2}` (resp.
  `(2 π ⌊λ⌋)^{(1 - β) / 2}`) in `\label{eq:powergrowthT2}` (resp. `\label{eq:powergrowthSM2}`)
  literally by `(2 π λ)^{(1 - α) / 2} e^{-h(λ)}` (resp. `(2 π λ)^{(1 - β) / 2} e^{-h(λ)}`) omits
  the exponent `1 - α` (resp. `1 - β`) on `e^{-h(λ)}` and fails for `α > 1` (resp. `β > 1`), e.g.
  at `λ = 2, α = 21 / 20` (resp. `λ = 2, α = 2, β = 21 / 20`)
  (`disprove_poissonTsallisEntropy_literal_lower_bound`,
  `disprove_poissonSharmaMittalEntropy_literal_lower_bound`). Raising `\label{eq:muenhanced}` to
  `α - 1` (resp. `β - 1`) gives the repaired factor `e^{-(1 - α) h(λ)}` (resp. `e^{-(1 - β) h(λ)}`)
  (`poissonTsallisEntropy_gt_repaired_of_one_lt`,
  `poissonSharmaMittalEntropy_gt_repaired_of_one_lt`).
-/

public section
noncomputable section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2411_16913

/-! ### 1. Mittag-Leffler comparison bounds for `poissonPsi` -/

private lemma rpow_mul_pow_eq_rpow_mul_rpow {c lam α : ℝ} (hc : 0 < c) (hlam : 0 < lam) (i : ℕ) :
    ((c * lam) ^ α) ^ i = c ^ (α * (i : ℝ)) * lam ^ ((i : ℝ) * α) := by
  rw [← Real.rpow_natCast ((c * lam) ^ α) i, ← Real.rpow_mul (by positivity),
    Real.mul_rpow hc.le hlam.le, mul_comm α (i : ℝ)]

/-- Mittag-Leffler upper bound on `poissonPsi α lam` for `α ∈ (0, 1)`, `γ ∈ [gammaStar, 1)`, and
`0 < lam`. -/
theorem poissonPsi_lt_estC1_mul_mittagLefflerOne {α γ lam : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (hγ : γ ∈ Set.Ico gammaStar 1) (hlam : 0 < lam) :
    poissonPsi α lam <
      estC1 α γ * Real.exp (-α * lam) * Real.mittagLefflerOne α ((α / γ * lam) ^ α) := by
  have hα_pos : 0 < α := hα.1
  have hγ_Ioo : γ ∈ Set.Ioo 0 1 := ⟨gammaStar_pos.trans_le hγ.1, hγ.2⟩
  have hC1_ge : 1 ≤ estC1 α γ := one_le_estC1_of_gammaStar_le hα hγ
  have hs_lhs := summable_rpow_div_factorial_rpow hα_pos hlam.le
  have hml_sum : HasSum
      (fun i : ℕ ↦ estC1 α γ * (((α / γ * lam) ^ α) ^ i / Real.Gamma (α * (i : ℝ) + 1)))
      (estC1 α γ * Real.mittagLefflerOne α ((α / γ * lam) ^ α)) := by
    rw [Real.mittagLefflerOne_def]
    exact (Real.hasSum_mittagLeffler hα_pos 1 ((α / γ * lam) ^ α)).mul_left (estC1 α γ)
  have hlt_succ : ∀ i : ℕ, 1 ≤ i →
      lam ^ ((i : ℝ) * α) / (i.factorial : ℝ) ^ α <
        estC1 α γ * (((α / γ * lam) ^ α) ^ i / Real.Gamma (α * (i : ℝ) + 1)) := fun i hi ↦ by
    have hx : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    have hG_pos : 0 < Real.Gamma (α * (i : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hest := Gamma_alpha_mul_add_one_div_Gamma_rpow_lt_estC1 hα hγ_Ioo hx
    rw [Real.Gamma_nat_eq_factorial i] at hest
    have hdiv : 1 / (i.factorial : ℝ) ^ α <
        estC1 α γ * (α / γ) ^ (α * (i : ℝ)) / Real.Gamma (α * (i : ℝ) + 1) := by
      rwa [lt_div_iff₀ hG_pos, one_div_mul_eq_div]
    have hmul := mul_lt_mul_of_pos_right hdiv (Real.rpow_pos_of_pos hlam ((i : ℝ) * α))
    have hrhs : estC1 α γ * (α / γ) ^ (α * (i : ℝ)) / Real.Gamma (α * (i : ℝ) + 1) *
          lam ^ ((i : ℝ) * α) =
        estC1 α γ * (((α / γ * lam) ^ α) ^ i / Real.Gamma (α * (i : ℝ) + 1)) := by
      rw [rpow_mul_pow_eq_rpow_mul_rpow (div_pos hα_pos hγ_Ioo.1) hlam i]; ring
    rwa [one_div_mul_eq_div, hrhs] at hmul
  have hle_all : ∀ i : ℕ, lam ^ ((i : ℝ) * α) / (i.factorial : ℝ) ^ α ≤
      estC1 α γ * (((α / γ * lam) ^ α) ^ i / Real.Gamma (α * (i : ℝ) + 1)) := fun i ↦ by
    rcases eq_or_ne i 0 with rfl | hi
    · simpa [Nat.factorial_zero, Real.Gamma_one] using hC1_ge
    · exact (hlt_succ i (Nat.one_le_iff_ne_zero.mpr hi)).le
  have htsum_lt : (∑' i : ℕ, lam ^ ((i : ℝ) * α) / (i.factorial : ℝ) ^ α) <
      estC1 α γ * Real.mittagLefflerOne α ((α / γ * lam) ^ α) := by
    rw [← hml_sum.tsum_eq]
    exact Summable.tsum_lt_tsum hle_all (hlt_succ 1 le_rfl) hs_lhs hml_sum.summable
  rw [poissonPsi_eq_exp_mul_tsum hα_pos hlam]
  exact (mul_lt_mul_of_pos_left htsum_lt (Real.exp_pos _)).trans_eq
    (by rw [show -lam * α = -α * lam by ring]; ring)

/-- Mittag-Leffler lower bound on `poissonPsi α lam` for `1 < α`, `γ ∈ [gammaStar, 1)`, and
`0 < lam`. -/
theorem estC2_mul_mittagLefflerOne_lt_poissonPsi {α γ lam : ℝ} (hα : 1 < α)
    (hγ : γ ∈ Set.Ico gammaStar 1) (hlam : 0 < lam) :
    estC2 α γ * Real.exp (-α * lam) * Real.mittagLefflerOne α ((α * γ * lam) ^ α) <
      poissonPsi α lam := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hγ_Ioo : γ ∈ Set.Ioo 0 1 := ⟨gammaStar_pos.trans_le hγ.1, hγ.2⟩
  have hC2_le : estC2 α γ ≤ 1 := estC2_le_one_of_gammaStar_le hα hγ
  have hs_rhs := summable_rpow_div_factorial_rpow hα_pos hlam.le
  have hml_sum : HasSum
      (fun i : ℕ ↦ estC2 α γ * (((α * γ * lam) ^ α) ^ i / Real.Gamma (α * (i : ℝ) + 1)))
      (estC2 α γ * Real.mittagLefflerOne α ((α * γ * lam) ^ α)) := by
    rw [Real.mittagLefflerOne_def]
    exact (Real.hasSum_mittagLeffler hα_pos 1 ((α * γ * lam) ^ α)).mul_left (estC2 α γ)
  have hlt_succ : ∀ i : ℕ, 1 ≤ i →
      estC2 α γ * (((α * γ * lam) ^ α) ^ i / Real.Gamma (α * (i : ℝ) + 1)) <
        lam ^ ((i : ℝ) * α) / (i.factorial : ℝ) ^ α := fun i hi ↦ by
    have hx : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    have hG_pos : 0 < Real.Gamma (α * (i : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hest := estC2_mul_rpow_lt_Gamma_alpha_mul_add_one_div_Gamma_rpow hα hγ_Ioo hx
    rw [Real.Gamma_nat_eq_factorial i] at hest
    have hdiv : estC2 α γ * (α * γ) ^ (α * (i : ℝ)) / Real.Gamma (α * (i : ℝ) + 1) <
        1 / (i.factorial : ℝ) ^ α := by
      rwa [div_lt_iff₀ hG_pos, one_div_mul_eq_div]
    have hmul := mul_lt_mul_of_pos_right hdiv (Real.rpow_pos_of_pos hlam ((i : ℝ) * α))
    have hlhs : estC2 α γ * (α * γ) ^ (α * (i : ℝ)) / Real.Gamma (α * (i : ℝ) + 1) *
          lam ^ ((i : ℝ) * α) =
        estC2 α γ * (((α * γ * lam) ^ α) ^ i / Real.Gamma (α * (i : ℝ) + 1)) := by
      rw [rpow_mul_pow_eq_rpow_mul_rpow (mul_pos hα_pos hγ_Ioo.1) hlam i]; ring
    rwa [hlhs, one_div_mul_eq_div] at hmul
  have hle_all : ∀ i : ℕ, estC2 α γ * (((α * γ * lam) ^ α) ^ i / Real.Gamma (α * (i : ℝ) + 1)) ≤
      lam ^ ((i : ℝ) * α) / (i.factorial : ℝ) ^ α := fun i ↦ by
    rcases eq_or_ne i 0 with rfl | hi
    · simpa [Nat.factorial_zero, Real.Gamma_one] using hC2_le
    · exact (hlt_succ i (Nat.one_le_iff_ne_zero.mpr hi)).le
  have htsum_lt : estC2 α γ * Real.mittagLefflerOne α ((α * γ * lam) ^ α) <
      ∑' i : ℕ, lam ^ ((i : ℝ) * α) / (i.factorial : ℝ) ^ α := by
    rw [← hml_sum.tsum_eq]
    exact Summable.tsum_lt_tsum hle_all (hlt_succ 1 le_rfl) hml_sum.summable hs_rhs
  rw [poissonPsi_eq_exp_mul_tsum hα_pos hlam]
  exact (mul_lt_mul_of_pos_left htsum_lt (Real.exp_pos _)).trans_eq'
    (by rw [show -lam * α = -α * lam by ring]; ring)

/-! ### 2. Auxiliary bound functions -/

/-- Auxiliary correction `h(λ) = 1 / 2 * log (1 + 1 / max (λ - 1) 1) - 1 / (12 * λ + 1)`. -/
def boundsH (lam : ℝ) : ℝ := 1 / 2 * Real.log (1 + 1 / max (lam - 1) 1) - 1 / (12 * lam + 1)
/-- Definitional unfolding of `boundsH`. -/
lemma boundsH_def (lam : ℝ) :
    boundsH lam = 1 / 2 * Real.log (1 + 1 / max (lam - 1) 1) - 1 / (12 * lam + 1) := by rfl
/-- Logarithmic lower bound `L(λ) = 1 / 2 * log (2 * π * λ) - boundsH λ` for Poisson entropies. -/
def entropyLowerBound (lam : ℝ) : ℝ := 1 / 2 * Real.log (2 * Real.pi * lam) - boundsH lam
/-- Definitional unfolding of `entropyLowerBound`. -/
lemma entropyLowerBound_def (lam : ℝ) :
    entropyLowerBound lam = 1 / 2 * Real.log (2 * Real.pi * lam) - boundsH lam := by rfl
/-- Upper bound `U_SH(λ) = 1 / 2 * log (2 * π * λ) + 1 + 1 / (6 * λ)` on Shannon entropy. -/
def shannonUpperBound (lam : ℝ) : ℝ := 1 / 2 * Real.log (2 * Real.pi * lam) + 1 + 1 / (6 * lam)
/-- Definitional unfolding of `shannonUpperBound`. -/
lemma shannonUpperBound_def (lam : ℝ) :
    shannonUpperBound lam = 1 / 2 * Real.log (2 * Real.pi * lam) + 1 + 1 / (6 * lam) := by rfl
/-- Mittag-Leffler upper bound `U_R(α, λ, γ)` on Poisson Rényi entropy in the regime `0 < α < 1`. -/
def renyiUpperBoundLtOne (α lam γ : ℝ) : ℝ :=
  (1 - α)⁻¹ * (Real.log (Real.mittagLefflerOne α ((α / γ * lam) ^ α)) - α * lam) +
    1 / 2 * Real.log (Real.pi / (-Real.exp 1 * Real.log γ)) +
    α / (2 * (1 - α)) * Real.log α + 1 / (12 * α * (1 - α)) + 1 / 2 * Real.log (1 - α)
/-- Definitional unfolding of `renyiUpperBoundLtOne`. -/
lemma renyiUpperBoundLtOne_def (α lam γ : ℝ) :
    renyiUpperBoundLtOne α lam γ =
      (1 - α)⁻¹ * (Real.log (Real.mittagLefflerOne α ((α / γ * lam) ^ α)) - α * lam) +
        1 / 2 * Real.log (Real.pi / (-Real.exp 1 * Real.log γ)) +
        α / (2 * (1 - α)) * Real.log α + 1 / (12 * α * (1 - α)) + 1 / 2 * Real.log (1 - α) := by rfl
/-- Mittag-Leffler upper bound `U_R(α, λ, γ)` on Poisson Rényi entropy in the regime `1 < α`. -/
def renyiUpperBoundGtOne (α lam γ : ℝ) : ℝ :=
  (α - 1)⁻¹ * (α * lam - Real.log (Real.mittagLefflerOne α ((α * γ * lam) ^ α))) +
    1 / 2 * Real.log (Real.pi / (-Real.exp 1 * Real.log γ)) -
    α / (2 * (α - 1)) * Real.log α + α / (12 * (α - 1)) + 1 / 2 * Real.log (α - 1)
/-- Definitional unfolding of `renyiUpperBoundGtOne`. -/
lemma renyiUpperBoundGtOne_def (α lam γ : ℝ) :
    renyiUpperBoundGtOne α lam γ =
      (α - 1)⁻¹ * (α * lam - Real.log (Real.mittagLefflerOne α ((α * γ * lam) ^ α))) +
        1 / 2 * Real.log (Real.pi / (-Real.exp 1 * Real.log γ)) -
        α / (2 * (α - 1)) * Real.log α + α / (12 * (α - 1)) + 1 / 2 * Real.log (α - 1) := by rfl
/-- Unified Mittag-Leffler upper bound `U_R(α, λ, γ)` on Poisson Rényi entropy for `α ≠ 1`. -/
def renyiUpperBound (α lam γ : ℝ) : ℝ :=
  if α < 1 then renyiUpperBoundLtOne α lam γ else renyiUpperBoundGtOne α lam γ
/-- Definitional unfolding of `renyiUpperBound`. -/
lemma renyiUpperBound_def (α lam γ : ℝ) :
    renyiUpperBound α lam γ =
      if α < 1 then renyiUpperBoundLtOne α lam γ else renyiUpperBoundGtOne α lam γ := by rfl
/-- Reduction of `renyiUpperBound α lam γ` when `α < 1`. -/
lemma renyiUpperBound_of_lt_one {α : ℝ} (hα : α < 1) (lam γ : ℝ) :
    renyiUpperBound α lam γ = renyiUpperBoundLtOne α lam γ := by
  rw [renyiUpperBound_def, ite_eq_left_iff.mpr fun h ↦ (h hα).elim]
/-- Reduction of `renyiUpperBound α lam γ` when `1 < α`. -/
lemma renyiUpperBound_of_one_lt {α : ℝ} (hα : 1 < α) (lam γ : ℝ) :
    renyiUpperBound α lam γ = renyiUpperBoundGtOne α lam γ := by
  rw [renyiUpperBound_def, ite_eq_right_iff.mpr fun h ↦ (not_lt_of_gt hα h).elim]

/-! ### 3. Disproof of `boundsH > 0` on `(0, ∞)` and sharp positivity threshold -/

/-- At `lam = 1 / 10`, `boundsH (1 / 10) = 1 / 2 * log 2 - 5 / 11 < 0`. -/
theorem boundsH_one_tenth_neg : boundsH (1 / 10) < 0 := by
  rw [boundsH_def, max_eq_right (by norm_num : (1 / 10 : ℝ) - 1 ≤ 1)]
  norm_num; linarith [Real.log_two_lt_d9]
/-- Disproof of the claim that `boundsH lam > 0` holds for every `lam > 0`. -/
theorem disprove_boundsH_pos_on_Ioi_zero : ¬ ∀ lam > (0 : ℝ), 0 < boundsH lam := fun h ↦ by
  linarith [h (1 / 10) (by norm_num), boundsH_one_tenth_neg]
private lemma boundsH_threshold_lt_one_fifth : (2 / Real.log 2 - 1) / 12 < (1 / 5 : ℝ) := by
  have hlog_gt : (0.693 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  linarith [div_lt_div_of_pos_left two_pos (by norm_num) hlog_gt]

/-- Positivity characterization on `(0, ∞)`: `0 < boundsH lam ↔ (2 / log 2 - 1) / 12 < lam`. -/
theorem boundsH_pos_iff {lam : ℝ} (hlam : 0 < lam) :
    0 < boundsH lam ↔ (2 / Real.log 2 - 1) / 12 < lam := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden_pos : 0 < 12 * lam + 1 := by linarith
  rcases le_or_gt lam 2 with hle2 | hgt2
  · rw [boundsH_def, max_eq_right (by linarith : lam - 1 ≤ 1),
      show (1 : ℝ) + 1 / 1 = 2 by norm_num, one_div_mul_eq_div, sub_pos,
      div_lt_div_iff₀ hden_pos two_pos]
    constructor <;> intro h
    · linarith [(div_lt_iff₀ hlog2_pos).mpr (by linarith : 2 < (12 * lam + 1) * Real.log 2)]
    · linarith [(div_lt_iff₀ hlog2_pos).mp (by linarith : 2 / Real.log 2 < 12 * lam + 1)]
  · have hrhs : (2 / Real.log 2 - 1) / 12 < lam :=
      boundsH_threshold_lt_one_fifth.trans (by linarith)
    suffices hlhs : 0 < boundsH lam from ⟨fun _ ↦ hrhs, fun _ ↦ hlhs⟩
    rw [boundsH_def, max_eq_left (by linarith : 1 ≤ lam - 1)]
    have hsub_pos : 0 < lam - 1 := by linarith
    have harg : 1 + 1 / (lam - 1) = ((lam - 1) / lam)⁻¹ := by
      field_simp [hsub_pos.ne', hlam.ne']; ring
    have hlog_gt : 1 / lam < Real.log (1 + 1 / (lam - 1)) := by
      rw [harg, Real.log_inv]
      have hlt := Real.log_lt_sub_one_of_pos (div_pos hsub_pos hlam)
        (by intro heq; have := (div_eq_one_iff_eq hlam.ne').mp heq; linarith)
      have hdiff : (lam - 1) / lam - 1 = -(1 / lam) := by field_simp [hlam.ne']; ring
      linarith
    have hfrac : 1 / (12 * lam + 1) < 1 / (2 * lam) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    linarith [show 1 / (2 * lam) = 1 / 2 * (1 / lam) by ring]
/-- Strict positivity `0 < boundsH lam` for all `lam ≥ 1 / 5`. -/
theorem boundsH_pos_of_one_fifth_le {lam : ℝ} (hlam : 1 / 5 ≤ lam) : 0 < boundsH lam :=
  (boundsH_pos_iff (by linarith)).mpr (boundsH_threshold_lt_one_fifth.trans_le hlam)
/-- Strict positivity `0 < boundsH lam` for all `lam > 1`. -/
theorem boundsH_pos_of_one_lt {lam : ℝ} (hlam : 1 < lam) : 0 < boundsH lam :=
  boundsH_pos_of_one_fifth_le (by linarith)

/-! ### 4. Enhanced mode bound and logarithmic lower bounds (`1 < lam`) -/

/-- Enhanced upper bound `poissonMode lam < 1 / √(2 * π * lam) * exp (boundsH lam)` (`1 < lam`). -/
theorem poissonMode_lt_inv_sqrt_mul_exp_boundsH {lam : ℝ} (hlam : 1 < lam) :
    poissonMode lam < 1 / Real.sqrt (2 * Real.pi * lam) * Real.exp (boundsH lam) := by
  refine (poissonMode_lt_enhanced hlam).trans_eq ?_
  have hmax_pos : 0 < max (lam - 1) 1 := lt_max_of_lt_right zero_lt_one
  rw [boundsH_def, mul_assoc, Real.rpow_def_of_pos (by positivity), ← Real.exp_add]
  congr 2; ring
private lemma entropyLowerBound_lt_neg_log_poissonMode {lam : ℝ} (hlam : 1 < lam) :
    entropyLowerBound lam < -Real.log (poissonMode lam) := by
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam
  have h2pi_pos : 0 < 2 * Real.pi * lam := by positivity
  have hlog := Real.log_lt_log (poissonMode_pos hlam_pos)
    (poissonMode_lt_inv_sqrt_mul_exp_boundsH hlam)
  rw [Real.log_mul (one_div_pos.mpr (Real.sqrt_pos.mpr h2pi_pos)).ne' (Real.exp_pos _).ne',
    one_div, Real.log_inv, Real.log_sqrt h2pi_pos.le, Real.log_exp] at hlog
  rw [entropyLowerBound_def]; linarith
/-- Strict lower bound `entropyLowerBound lam < poissonShannonEntropy lam` for `1 < lam`. -/
theorem entropyLowerBound_lt_poissonShannonEntropy {lam : ℝ} (hlam : 1 < lam) :
    entropyLowerBound lam < poissonShannonEntropy lam :=
  (entropyLowerBound_lt_neg_log_poissonMode hlam).trans_le
    (neg_log_poissonMode_le_poissonShannonEntropy (zero_lt_one.trans hlam))
/-- Lower bound `entropyLowerBound lam ≤ poissonShannonEntropy lam` for `1 < lam`. -/
theorem entropyLowerBound_le_poissonShannonEntropy {lam : ℝ} (hlam : 1 < lam) :
    entropyLowerBound lam ≤ poissonShannonEntropy lam :=
  (entropyLowerBound_lt_poissonShannonEntropy hlam).le
/-- Strict lower bound `entropyLowerBound lam < poissonRenyiEntropy α lam` (`0 < α ≠ 1 < lam`). -/
theorem entropyLowerBound_lt_poissonRenyiEntropy {α lam : ℝ} (hα : 0 < α) (hα1 : α ≠ 1)
    (hlam : 1 < lam) : entropyLowerBound lam < poissonRenyiEntropy α lam :=
  (entropyLowerBound_lt_neg_log_poissonMode hlam).trans_le
    (neg_log_poissonMode_le_poissonRenyiEntropy hα hα1 (zero_lt_one.trans hlam))
/-- Lower bound `entropyLowerBound lam ≤ poissonRenyiEntropy α lam` (`0 < α ≠ 1 < lam`). -/
theorem entropyLowerBound_le_poissonRenyiEntropy {α lam : ℝ} (hα : 0 < α) (hα1 : α ≠ 1)
    (hlam : 1 < lam) : entropyLowerBound lam ≤ poissonRenyiEntropy α lam :=
  (entropyLowerBound_lt_poissonRenyiEntropy hα hα1 hlam).le
/-- Strict lower bound `entropyLowerBound lam < poissonGenRenyiOne α lam` (`0 < α`, `1 < lam`). -/
theorem entropyLowerBound_lt_poissonGenRenyiOne {α lam : ℝ} (hα : 0 < α) (hlam : 1 < lam) :
    entropyLowerBound lam < poissonGenRenyiOne α lam :=
  (entropyLowerBound_lt_neg_log_poissonMode hlam).trans_le
    (neg_log_poissonMode_le_poissonGenRenyiOne hα (zero_lt_one.trans hlam))
/-- Lower bound `entropyLowerBound lam ≤ poissonGenRenyiOne α lam` (`0 < α`, `1 < lam`). -/
theorem entropyLowerBound_le_poissonGenRenyiOne {α lam : ℝ} (hα : 0 < α) (hlam : 1 < lam) :
    entropyLowerBound lam ≤ poissonGenRenyiOne α lam :=
  (entropyLowerBound_lt_poissonGenRenyiOne hα hlam).le
/-- Strict bound `entropyLowerBound lam < poissonGenRenyiTwo α β lam` (`0 < α, β`, `α ≠ β`,
`1 < lam`). -/
theorem entropyLowerBound_lt_poissonGenRenyiTwo {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hne : α ≠ β) (hlam : 1 < lam) : entropyLowerBound lam < poissonGenRenyiTwo α β lam :=
  (entropyLowerBound_lt_neg_log_poissonMode hlam).trans_le
    (neg_log_poissonMode_le_poissonGenRenyiTwo hα hβ hne (zero_lt_one.trans hlam))
/-- Lower bound `entropyLowerBound lam ≤ poissonGenRenyiTwo α β lam` (`0 < α, β`, `α ≠ β`,
`1 < lam`). -/
theorem entropyLowerBound_le_poissonGenRenyiTwo {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hne : α ≠ β) (hlam : 1 < lam) : entropyLowerBound lam ≤ poissonGenRenyiTwo α β lam :=
  (entropyLowerBound_lt_poissonGenRenyiTwo hα hβ hne hlam).le

/-! ### 5. Explicit upper bound for Poisson Shannon entropy (`1 ≤ lam`) -/

private lemma log_factorial_succ_lt (i : ℕ) :
    Real.log ((i + 1).factorial : ℝ) <
      1 / 2 * Real.log (2 * Real.pi * ((i + 1 : ℕ) : ℝ)) +
        ((i + 1 : ℕ) : ℝ) * Real.log (((i + 1 : ℕ) : ℝ) / Real.exp 1) +
        1 / (12 * ((i + 1 : ℕ) : ℝ)) := by
  have hk_pos : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
  have hrem := Real.robbinsRem_lt_one_div_twelve_mul (Nat.succ_le_succ (Nat.zero_le i))
  rw [Real.robbinsRem_def] at hrem
  rw [Real.log_div hk_pos.ne' (Real.exp_ne_zero 1), Real.log_exp]; linarith

private lemma tsum_poissonProb_succ_mul_log_two_pi_lt {lam : ℝ} (hlam : 1 ≤ lam) :
    Summable (fun i : ℕ ↦
      poissonProb lam (i + 1) * (1 / 2 * Real.log (2 * Real.pi * ((i + 1 : ℕ) : ℝ)))) ∧
    (∑' i : ℕ, poissonProb lam (i + 1) *
        (1 / 2 * Real.log (2 * Real.pi * ((i + 1 : ℕ) : ℝ)))) <
      1 / 2 * Real.log (2 * Real.pi * lam) := by
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
  have hs_p1 : Summable (fun i : ℕ ↦ poissonProb lam (i + 1)) :=
    (summable_nat_add_iff 1).mpr (hasSum_poissonProb lam).summable
  have hs_kp1 : Summable (fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ) * poissonProb lam (i + 1)) :=
    (summable_nat_add_iff 1).mpr (hasSum_nat_mul_poissonProb lam).summable
  have hs_maj := (hs_p1.mul_left (1 / 2 * (Real.log (2 * Real.pi * lam) - 1))).add
    (hs_kp1.mul_left (1 / (2 * lam)))
  have hterm_le : ∀ i : ℕ,
      poissonProb lam (i + 1) * (1 / 2 * Real.log (2 * Real.pi * ((i + 1 : ℕ) : ℝ))) ≤
        (1 / 2 * (Real.log (2 * Real.pi * lam) - 1)) * poissonProb lam (i + 1) +
          (1 / (2 * lam)) * (((i + 1 : ℕ) : ℝ) * poissonProb lam (i + 1)) := fun i ↦ by
    have hk_pos : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
    have hsplit : Real.log (2 * Real.pi * ((i + 1 : ℕ) : ℝ)) =
        Real.log (2 * Real.pi * lam) + Real.log (((i + 1 : ℕ) : ℝ) / lam) := by
      rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp [hlam_pos.ne']
    have h1 : 1 / 2 * Real.log (2 * Real.pi * ((i + 1 : ℕ) : ℝ)) ≤
        1 / 2 * (Real.log (2 * Real.pi * lam) + (((i + 1 : ℕ) : ℝ) / lam - 1)) := by
      rw [hsplit]; linarith [Real.log_le_sub_one_of_pos (div_pos hk_pos hlam_pos)]
    exact (mul_le_mul_of_nonneg_left h1 (poissonProb_nonneg hlam_pos.le _)).trans_eq (by ring)
  have hs_lhs : Summable (fun i : ℕ ↦
      poissonProb lam (i + 1) * (1 / 2 * Real.log (2 * Real.pi * ((i + 1 : ℕ) : ℝ)))) := by
    refine Summable.of_nonneg_of_le (fun i ↦ ?_) hterm_le hs_maj
    have : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i
    exact mul_nonneg (poissonProb_nonneg hlam_pos.le _)
      (mul_nonneg (by norm_num) (Real.log_nonneg (by nlinarith [Real.pi_gt_d4])))
  refine ⟨hs_lhs, ?_⟩
  have hsum_p1 : (∑' i : ℕ, poissonProb lam (i + 1)) = 1 - Real.exp (-lam) := by
    have h0 := (hasSum_poissonProb lam).summable.tsum_eq_zero_add
    rw [tsum_poissonProb, poissonProb_zero] at h0; linarith
  have hsum_kp1 : (∑' i : ℕ, ((i + 1 : ℕ) : ℝ) * poissonProb lam (i + 1)) = lam := by
    rw [tsum_congr (poissonProb_succ_mul lam), tsum_mul_left, tsum_poissonProb, mul_one]
  have hmaj_eq : (∑' i : ℕ, ((1 / 2 * (Real.log (2 * Real.pi * lam) - 1)) *
        poissonProb lam (i + 1) +
        (1 / (2 * lam)) * (((i + 1 : ℕ) : ℝ) * poissonProb lam (i + 1)))) =
      1 / 2 * Real.log (2 * Real.pi * lam) -
        1 / 2 * Real.exp (-lam) * (Real.log (2 * Real.pi * lam) - 1) := by
    rw [(hs_p1.mul_left _).tsum_add (hs_kp1.mul_left _), tsum_mul_left, tsum_mul_left,
      hsum_p1, hsum_kp1]
    field_simp [hlam_pos.ne']; ring
  have hlog_gt1 : 1 < Real.log (2 * Real.pi * lam) := by
    have := Real.log_lt_log (Real.exp_pos 1)
      (by nlinarith [Real.pi_gt_d4, Real.exp_one_lt_d9] : Real.exp 1 < 2 * Real.pi * lam)
    rwa [Real.log_exp] at this
  have hgap_pos : 0 < 1 / 2 * Real.exp (-lam) * (Real.log (2 * Real.pi * lam) - 1) :=
    mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) (sub_pos.mpr hlog_gt1)
  linarith [hs_lhs.tsum_le_tsum hterm_le hs_maj, hmaj_eq]

private lemma tsum_poissonProb_succ_mul_k_log_div_e_le {lam : ℝ} (hlam : 0 < lam) :
    Summable (fun i : ℕ ↦
      poissonProb lam (i + 1) * (((i + 1 : ℕ) : ℝ) * Real.log (((i + 1 : ℕ) : ℝ) / Real.exp 1))) ∧
    (∑' i : ℕ, poissonProb lam (i + 1) *
        (((i + 1 : ℕ) : ℝ) * Real.log (((i + 1 : ℕ) : ℝ) / Real.exp 1))) ≤
      lam * Real.log ((lam + 1) / Real.exp 1) := by
  have hs_p := (hasSum_poissonProb lam).summable
  have hs_kp := (hasSum_nat_mul_poissonProb lam).summable
  have hs_log_succ : Summable (fun i : ℕ ↦ poissonProb lam i * Real.log ((i + 1 : ℕ) : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (poissonProb_nonneg hlam.le i)
      (Real.log_nonneg (by exact_mod_cast Nat.succ_pos i))) (fun i ↦ ?_) hs_kp
    have hlog_le : Real.log ((i + 1 : ℕ) : ℝ) ≤ (i : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((i + 1 : ℕ) : ℝ))
      push_cast at h ⊢; linarith
    exact (mul_le_mul_of_nonneg_left hlog_le (poissonProb_nonneg hlam.le i)).trans_eq
      (mul_comm _ _)
  have hs_inner : Summable (fun i : ℕ ↦
      poissonProb lam i * Real.log (((i + 1 : ℕ) : ℝ) / Real.exp 1)) :=
    (hs_log_succ.sub hs_p).congr fun i ↦ by
      rw [Real.log_div (by positivity) (Real.exp_ne_zero 1), Real.log_exp]; ring
  have hcongr_term : ∀ i : ℕ,
      poissonProb lam (i + 1) * (((i + 1 : ℕ) : ℝ) * Real.log (((i + 1 : ℕ) : ℝ) / Real.exp 1)) =
        lam * (poissonProb lam i * Real.log (((i + 1 : ℕ) : ℝ) / Real.exp 1)) := fun i ↦ by
    rw [← mul_assoc, mul_comm (poissonProb lam (i + 1)), poissonProb_succ_mul]; ring
  have hs_lhs := (hs_inner.mul_left lam).congr fun i ↦ (hcongr_term i).symm
  refine ⟨hs_lhs, ?_⟩
  have hs_maj := (hs_p.mul_left (Real.log ((lam + 1) / Real.exp 1) - 1 + (lam + 1)⁻¹)).add
    (hs_kp.mul_left (lam + 1)⁻¹)
  have hinner_le : ∀ i : ℕ, poissonProb lam i * Real.log (((i + 1 : ℕ) : ℝ) / Real.exp 1) ≤
      (Real.log ((lam + 1) / Real.exp 1) - 1 + (lam + 1)⁻¹) * poissonProb lam i +
        (lam + 1)⁻¹ * ((i : ℝ) * poissonProb lam i) := fun i ↦ by
    have hsplit : Real.log (((i + 1 : ℕ) : ℝ) / Real.exp 1) =
        Real.log ((lam + 1) / Real.exp 1) + Real.log (((i + 1 : ℕ) : ℝ) / (lam + 1)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1; field_simp [(Real.exp_ne_zero 1), (by positivity : lam + 1 ≠ 0)]
    have h1 : Real.log (((i + 1 : ℕ) : ℝ) / Real.exp 1) ≤
        Real.log ((lam + 1) / Real.exp 1) + (((i + 1 : ℕ) : ℝ) / (lam + 1) - 1) := by
      rw [hsplit]; linarith [Real.log_le_sub_one_of_pos (by positivity :
        0 < ((i + 1 : ℕ) : ℝ) / (lam + 1))]
    refine (mul_le_mul_of_nonneg_left h1 (poissonProb_nonneg hlam.le i)).trans_eq ?_
    push_cast; field_simp [show lam + 1 ≠ 0 by positivity]; ring
  have hmaj_eq : (∑' i : ℕ, ((Real.log ((lam + 1) / Real.exp 1) - 1 + (lam + 1)⁻¹) *
        poissonProb lam i + (lam + 1)⁻¹ * ((i : ℝ) * poissonProb lam i))) =
      Real.log ((lam + 1) / Real.exp 1) := by
    rw [(hs_p.mul_left _).tsum_add (hs_kp.mul_left _), tsum_mul_left, tsum_mul_left,
      tsum_poissonProb, tsum_nat_mul_poissonProb]
    field_simp [show lam + 1 ≠ 0 by positivity]; ring
  rw [tsum_congr hcongr_term, tsum_mul_left]
  exact mul_le_mul_of_nonneg_left
    ((hs_inner.tsum_le_tsum hinner_le hs_maj).trans_eq hmaj_eq) hlam.le

private lemma tsum_poissonProb_succ_div_twelve_lt {lam : ℝ} (hlam : 0 < lam) :
    Summable (fun i : ℕ ↦ poissonProb lam (i + 1) * (1 / (12 * ((i + 1 : ℕ) : ℝ)))) ∧
    (∑' i : ℕ, poissonProb lam (i + 1) * (1 / (12 * ((i + 1 : ℕ) : ℝ)))) < 1 / (6 * lam) := by
  have hs_p2 : Summable (fun i : ℕ ↦ poissonProb lam (i + 2)) :=
    (summable_nat_add_iff 2).mpr (hasSum_poissonProb lam).summable
  have hs_maj := hs_p2.mul_left (1 / (6 * lam))
  have hterm_le : ∀ i : ℕ, poissonProb lam (i + 1) * (1 / (12 * ((i + 1 : ℕ) : ℝ))) ≤
      (1 / (6 * lam)) * poissonProb lam (i + 2) := fun i ↦ by
    have hk2_pos : (0 : ℝ) < ((i + 2 : ℕ) : ℝ) := by positivity
    have hfrac_le : 1 / (12 * ((i + 1 : ℕ) : ℝ)) ≤ 1 / (6 * ((i + 2 : ℕ) : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
    have hrec' : poissonProb lam (i + 1) = ((i + 2 : ℕ) : ℝ) * poissonProb lam (i + 2) / lam := by
      rw [eq_div_iff hlam.ne', mul_comm, ← poissonProb_succ_mul lam (i + 1)]
    have hid : poissonProb lam (i + 1) * (1 / (6 * ((i + 2 : ℕ) : ℝ))) =
        (1 / (6 * lam)) * poissonProb lam (i + 2) := by
      rw [hrec']; field_simp [hlam.ne', hk2_pos.ne']
    exact (mul_le_mul_of_nonneg_left hfrac_le (poissonProb_nonneg hlam.le _)).trans_eq hid
  have hs_lhs := Summable.of_nonneg_of_le
    (fun i ↦ mul_nonneg (poissonProb_nonneg hlam.le _) (by positivity)) hterm_le hs_maj
  refine ⟨hs_lhs, ?_⟩
  have h0 := (hasSum_poissonProb lam).summable.tsum_eq_zero_add
  have h1 := ((summable_nat_add_iff 1).mpr (hasSum_poissonProb lam).summable).tsum_eq_zero_add
  have hp2_lt1 : (∑' i : ℕ, poissonProb lam (i + 2)) < 1 := by
    rw [tsum_poissonProb] at h0; linarith [poissonProb_pos hlam 0, poissonProb_pos hlam 1]
  exact (hs_lhs.tsum_le_tsum hterm_le hs_maj).trans_lt
    ((tsum_mul_left.trans_lt (mul_lt_mul_of_pos_left hp2_lt1 (by positivity))).trans_eq (mul_one _))

/-- Strict upper bound `poissonShannonEntropy lam < shannonUpperBound lam` for `1 ≤ lam`. -/
theorem poissonShannonEntropy_lt_shannonUpperBound {lam : ℝ} (hlam : 1 ≤ lam) :
    poissonShannonEntropy lam < shannonUpperBound lam := by
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
  obtain ⟨hs1, hlt1⟩ := tsum_poissonProb_succ_mul_log_two_pi_lt hlam
  obtain ⟨hs2, hle2⟩ := tsum_poissonProb_succ_mul_k_log_div_e_le hlam_pos
  obtain ⟨hs3, hlt3⟩ := tsum_poissonProb_succ_div_twelve_lt hlam_pos
  have hs_pfac : Summable (fun i : ℕ ↦
      poissonProb lam (i + 1) * Real.log ((i + 1).factorial : ℝ)) := by
    have hs0 := (summable_nat_add_iff 1).mpr
      (summable_log_factorial_mul_rpow_div_factorial_rpow zero_lt_one hlam_pos.le)
    refine (hs0.mul_left (Real.exp (-lam))).congr fun i ↦ ?_
    rw [poissonProb_def, mul_one, Real.rpow_natCast, Real.rpow_one]; ring
  have hsh_eq : poissonShannonEntropy lam = -lam * Real.log (lam / Real.exp 1) +
      ∑' i : ℕ, poissonProb lam (i + 1) * Real.log ((i + 1).factorial : ℝ) := by
    rw [poissonShannonEntropy_eq_tsum_from_one hlam_pos, ← tsum_mul_left]
    congr 1; exact tsum_congr fun i ↦ by rw [poissonProb_def]; ring
  have htsum_le : (∑' i : ℕ, poissonProb lam (i + 1) * Real.log ((i + 1).factorial : ℝ)) ≤
      (∑' i : ℕ, poissonProb lam (i + 1) *
          (1 / 2 * Real.log (2 * Real.pi * ((i + 1 : ℕ) : ℝ)))) +
        (∑' i : ℕ, poissonProb lam (i + 1) *
          (((i + 1 : ℕ) : ℝ) * Real.log (((i + 1 : ℕ) : ℝ) / Real.exp 1))) +
        (∑' i : ℕ, poissonProb lam (i + 1) * (1 / (12 * ((i + 1 : ℕ) : ℝ)))) := by
    rw [← hs1.tsum_add hs2, ← (hs1.add hs2).tsum_add hs3]
    refine hs_pfac.tsum_le_tsum (fun i ↦ ?_) ((hs1.add hs2).add hs3)
    exact (mul_le_mul_of_nonneg_left (log_factorial_succ_lt i).le
      (poissonProb_nonneg hlam_pos.le (i + 1))).trans_eq (by ring)
  have hlog_comb :
      -lam * Real.log (lam / Real.exp 1) + lam * Real.log ((lam + 1) / Real.exp 1) < 1 := by
    have hdiff : Real.log ((lam + 1) / Real.exp 1) - Real.log (lam / Real.exp 1) =
        Real.log (1 + 1 / lam) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1; field_simp [hlam_pos.ne', (Real.exp_ne_zero 1)]
    have hlt_inv : Real.log (1 + 1 / lam) < 1 / lam := by
      linarith [Real.log_lt_sub_one_of_pos (by positivity : 0 < 1 + 1 / lam)
        (by intro heq; linarith [one_div_pos.mpr hlam_pos])]
    have hmul := mul_lt_mul_of_pos_left hlt_inv hlam_pos
    rw [mul_one_div_cancel hlam_pos.ne'] at hmul
    calc
      -lam * Real.log (lam / Real.exp 1) + lam * Real.log ((lam + 1) / Real.exp 1)
          = lam * (Real.log ((lam + 1) / Real.exp 1) - Real.log (lam / Real.exp 1)) := by ring
      _ = lam * Real.log (1 + 1 / lam) := by rw [hdiff]
      _ < 1 := hmul
  rw [hsh_eq, shannonUpperBound_def]; linarith

/-- Upper bound `poissonShannonEntropy lam ≤ shannonUpperBound lam` for `1 < lam`. -/
theorem poissonShannonEntropy_le_shannonUpperBound {lam : ℝ} (hlam : 1 < lam) :
    poissonShannonEntropy lam ≤ shannonUpperBound lam :=
  (poissonShannonEntropy_lt_shannonUpperBound hlam.le).le

/-! ### 6. Mittag-Leffler upper bounds for Poisson Rényi entropy -/

private lemma log_estD_eq {α γ : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) (hγ : γ ∈ Set.Ioo 0 1) :
    Real.log (estD α γ) = |α - 1| / 2 *
      (Real.log (Real.pi / (-Real.exp 1 * Real.log γ)) + Real.log |α - 1| - Real.log α) := by
  have hneg_log_pos : 0 < -Real.log γ := neg_pos.mpr (Real.log_neg hγ.1 hγ.2)
  have hden_pos : 0 < -Real.exp 1 * Real.log γ := by have := Real.exp_pos 1; nlinarith
  have habs_pos : 0 < |α - 1| := abs_pos.mpr (sub_ne_zero.mpr hα1)
  have hbase_eq : Real.pi * |α - 1| / (-Real.exp 1 * α * Real.log γ) =
      Real.pi / (-Real.exp 1 * Real.log γ) * |α - 1| / α := by
    field_simp [hα.ne', (Real.exp_ne_zero 1), hneg_log_pos.ne']
  rw [estD_def, Real.log_rpow (by rw [hbase_eq]; positivity), hbase_eq,
    Real.log_div (mul_pos (div_pos Real.pi_pos hden_pos) habs_pos).ne' hα.ne',
    Real.log_mul (div_pos Real.pi_pos hden_pos).ne' habs_pos.ne']
/-- Mittag-Leffler upper bound on `poissonRenyiEntropy α lam` (`α ∈ (0, 1)`, `γ ∈ [gammaStar, 1)`,
`0 < lam`). -/
theorem poissonRenyiEntropy_lt_renyiUpperBoundLtOne {α γ lam : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (hγ : γ ∈ Set.Ico gammaStar 1) (hlam : 0 < lam) :
    poissonRenyiEntropy α lam < renyiUpperBoundLtOne α lam γ := by
  have hα_pos : 0 < α := hα.1
  have hγ_pos : 0 < γ := gammaStar_pos.trans_le hγ.1
  have hγ_Ioo : γ ∈ Set.Ioo 0 1 := ⟨hγ_pos, hγ.2⟩
  have h1mα : 0 < 1 - α := sub_pos.mpr hα.2
  have hC1_pos : 0 < estC1 α γ := estC1_pos hα_pos hα.2.ne hγ_Ioo
  have hml_pos : 0 < Real.mittagLefflerOne α ((α / γ * lam) ^ α) :=
    Real.mittagLefflerOne_pos hα_pos (by positivity)
  have hlog_lt := Real.log_lt_log (poissonPsi_pos hα_pos hlam)
    (poissonPsi_lt_estC1_mul_mittagLefflerOne hα hγ hlam)
  rw [poissonRenyiEntropy_eq_log_poissonPsi]
  refine (mul_lt_mul_of_pos_left hlog_lt (inv_pos.mpr h1mα)).trans_eq ?_
  have habs : |α - 1| = 1 - α := by rw [abs_of_neg (sub_neg.mpr hα.2)]; ring
  have hlog_C1 : Real.log (estC1 α γ) =
      1 / 2 * Real.log α + 1 / (12 * α) + Real.log (estD α γ) := by
    rw [estC1_def, Real.log_mul (mul_pos (Real.sqrt_pos.mpr hα_pos) (Real.exp_pos _)).ne'
      (estD_pos hα_pos hα.2.ne hγ_Ioo).ne',
      Real.log_mul (Real.sqrt_pos.mpr hα_pos).ne' (Real.exp_pos _).ne',
      Real.log_sqrt hα_pos.le, Real.log_exp]; ring
  rw [Real.log_mul (mul_pos hC1_pos (Real.exp_pos _)).ne' hml_pos.ne',
    Real.log_mul hC1_pos.ne' (Real.exp_pos _).ne', Real.log_exp, hlog_C1,
    log_estD_eq hα_pos hα.2.ne hγ_Ioo, habs, renyiUpperBoundLtOne_def]
  field_simp [h1mα.ne', hα_pos.ne']; ring
/-- Mittag-Leffler upper bound on `poissonRenyiEntropy α lam` (`1 < α`, `γ ∈ [gammaStar, 1)`,
`0 < lam`). -/
theorem poissonRenyiEntropy_lt_renyiUpperBoundGtOne {α γ lam : ℝ} (hα : 1 < α)
    (hγ : γ ∈ Set.Ico gammaStar 1) (hlam : 0 < lam) :
    poissonRenyiEntropy α lam < renyiUpperBoundGtOne α lam γ := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hγ_pos : 0 < γ := gammaStar_pos.trans_le hγ.1
  have hγ_Ioo : γ ∈ Set.Ioo 0 1 := ⟨hγ_pos, hγ.2⟩
  have hαm1 : 0 < α - 1 := sub_pos.mpr hα
  have hC2_pos : 0 < estC2 α γ := estC2_pos hα_pos hα.ne' hγ_Ioo
  have hml_pos : 0 < Real.mittagLefflerOne α ((α * γ * lam) ^ α) :=
    Real.mittagLefflerOne_pos hα_pos (by positivity)
  have hlog_lt := Real.log_lt_log (mul_pos (mul_pos hC2_pos (Real.exp_pos _)) hml_pos)
    (estC2_mul_mittagLefflerOne_lt_poissonPsi hα hγ hlam)
  rw [poissonRenyiEntropy_eq_log_poissonPsi]
  refine (mul_lt_mul_of_neg_left hlog_lt (inv_lt_zero.mpr (sub_neg.mpr hα))).trans_eq ?_
  have hlog_C2 : Real.log (estC2 α γ) =
      1 / 2 * Real.log α - α / 12 - Real.log (estD α γ) := by
    rw [estC2_def, Real.log_div (mul_pos (Real.sqrt_pos.mpr hα_pos) (Real.exp_pos _)).ne'
      (estD_pos hα_pos hα.ne' hγ_Ioo).ne',
      Real.log_mul (Real.sqrt_pos.mpr hα_pos).ne' (Real.exp_pos _).ne',
      Real.log_sqrt hα_pos.le, Real.log_exp]; ring
  rw [show (1 - α)⁻¹ = -(α - 1)⁻¹ by rw [show 1 - α = -(α - 1) by ring, inv_neg],
    Real.log_mul (mul_pos hC2_pos (Real.exp_pos _)).ne' hml_pos.ne',
    Real.log_mul hC2_pos.ne' (Real.exp_pos _).ne', Real.log_exp, hlog_C2,
    log_estD_eq hα_pos hα.ne' hγ_Ioo, abs_of_pos hαm1, renyiUpperBoundGtOne_def]
  field_simp [hαm1.ne']; ring
/-- Unified Mittag-Leffler upper bound `poissonRenyiEntropy α lam < renyiUpperBound α lam γ` for
`0 < α`, `α ≠ 1`, `γ ∈ [gammaStar, 1)`, and `1 < lam`. -/
theorem poissonRenyiEntropy_lt_renyiUpperBound {α γ lam : ℝ} (hα : 0 < α) (hα1 : α ≠ 1)
    (hγ : γ ∈ Set.Ico gammaStar 1) (hlam : 1 < lam) :
    poissonRenyiEntropy α lam < renyiUpperBound α lam γ := by
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · rw [renyiUpperBound_of_lt_one hlt]
    exact poissonRenyiEntropy_lt_renyiUpperBoundLtOne ⟨hα, hlt⟩ hγ (zero_lt_one.trans hlam)
  · rw [renyiUpperBound_of_one_lt hgt]
    exact poissonRenyiEntropy_lt_renyiUpperBoundGtOne hgt hγ (zero_lt_one.trans hlam)

/-! ### 7. Tsallis and Sharma--Mittal lower bounds and counterexamples for `α > 1` / `β > 1` -/

private lemma inv_sqrt_mul_exp_boundsH_rpow {lam : ℝ} (hlam : 0 < lam) (γ : ℝ) :
    (1 / Real.sqrt (2 * Real.pi * lam) * Real.exp (boundsH lam)) ^ (γ - 1) =
      (2 * Real.pi * lam) ^ ((1 - γ) / 2) * Real.exp (-(1 - γ) * boundsH lam) := by
  have h2pi_pos : 0 < 2 * Real.pi * lam := by positivity
  have hsqrt_inv : 1 / Real.sqrt (2 * Real.pi * lam) = (2 * Real.pi * lam) ^ (-1 / 2 : ℝ) := by
    rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg h2pi_pos.le]; ring_nf
  rw [hsqrt_inv, Real.mul_rpow (by positivity) (Real.exp_nonneg _), ← Real.rpow_mul h2pi_pos.le,
    ← Real.exp_mul]
  congr 1 <;> [congr 1; congr 1] <;> ring
private lemma mode_bound_gt_repaired_of_lt_one {γ lam : ℝ} (hγ : γ ∈ Set.Ioo 0 1)
    (hlam : 1 < lam) :
    (1 - γ)⁻¹ * ((2 * Real.pi * lam) ^ ((1 - γ) / 2) * Real.exp (-(1 - γ) * boundsH lam) - 1) <
      (1 - γ)⁻¹ * (poissonMode lam ^ (γ - 1) - 1) := by
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam
  have hrpow_lt := Real.rpow_lt_rpow_of_neg (poissonMode_pos hlam_pos)
    (poissonMode_lt_inv_sqrt_mul_exp_boundsH hlam) (sub_neg.mpr hγ.2)
  rw [inv_sqrt_mul_exp_boundsH_rpow hlam_pos γ] at hrpow_lt
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right hrpow_lt 1) (inv_pos.mpr (sub_pos.mpr hγ.2))
private lemma literal_lt_repaired_of_lt_one {γ lam : ℝ} (hγ : γ ∈ Set.Ioo 0 1) (hlam : 1 < lam) :
    (1 - γ)⁻¹ * ((2 * Real.pi * lam) ^ ((1 - γ) / 2) * Real.exp (-boundsH lam) - 1) <
      (1 - γ)⁻¹ *
        ((2 * Real.pi * lam) ^ ((1 - γ) / 2) * Real.exp (-(1 - γ) * boundsH lam) - 1) := by
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam
  have hexp_lt : Real.exp (-boundsH lam) < Real.exp (-(1 - γ) * boundsH lam) :=
    Real.exp_lt_exp.mpr (by nlinarith [hγ.1, boundsH_pos_of_one_lt hlam])
  have hmul_lt := mul_lt_mul_of_pos_left hexp_lt
    (Real.rpow_pos_of_pos (by positivity : 0 < 2 * Real.pi * lam) ((1 - γ) / 2))
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right hmul_lt 1) (inv_pos.mpr (sub_pos.mpr hγ.2))
private lemma mode_bound_gt_repaired_of_one_lt {γ lam : ℝ} (hγ : 1 < γ) (hlam : 1 < lam) :
    (γ - 1)⁻¹ * (1 - (2 * Real.pi * lam) ^ ((1 - γ) / 2) * Real.exp (-(1 - γ) * boundsH lam)) <
      (1 - γ)⁻¹ * (poissonMode lam ^ (γ - 1) - 1) := by
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam
  have hrpow_lt := Real.rpow_lt_rpow (poissonMode_pos hlam_pos).le
    (poissonMode_lt_inv_sqrt_mul_exp_boundsH hlam) (sub_pos.mpr hγ)
  rw [inv_sqrt_mul_exp_boundsH_rpow hlam_pos γ] at hrpow_lt
  rw [show (1 - γ)⁻¹ * (poissonMode lam ^ (γ - 1) - 1) =
    (γ - 1)⁻¹ * (1 - poissonMode lam ^ (γ - 1)) by
      rw [show 1 - γ = -(γ - 1) by ring, inv_neg, neg_mul, ← mul_neg, neg_sub]]
  exact mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr (sub_pos.mpr hγ))

/-- Repaired continuous lower bound on `poissonTsallisEntropy α lam` (`α ∈ (0, 1)`, `1 < lam`). -/
theorem poissonTsallisEntropy_gt_repaired_of_lt_one {α lam : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (hlam : 1 < lam) :
    (1 - α)⁻¹ * ((2 * Real.pi * lam) ^ ((1 - α) / 2) * Real.exp (-(1 - α) * boundsH lam) - 1) <
      poissonTsallisEntropy α lam :=
  (mode_bound_gt_repaired_of_lt_one hα hlam).trans_le
    (poissonTsallisEntropy_ge_poissonMode_bound hα.1 hα.2.ne (zero_lt_one.trans hlam))
/-- Literal `exp (-boundsH lam)` lower bound on `poissonTsallisEntropy α lam` (`α ∈ (0, 1)`,
`1 < lam`). -/
theorem poissonTsallisEntropy_gt_literal_of_lt_one {α lam : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (hlam : 1 < lam) :
    (1 - α)⁻¹ * ((2 * Real.pi * lam) ^ ((1 - α) / 2) * Real.exp (-boundsH lam) - 1) <
      poissonTsallisEntropy α lam :=
  (literal_lt_repaired_of_lt_one hα hlam).trans
    (poissonTsallisEntropy_gt_repaired_of_lt_one hα hlam)
/-- Repaired continuous lower bound on `poissonTsallisEntropy α lam` (`1 < α`, `1 < lam`). -/
theorem poissonTsallisEntropy_gt_repaired_of_one_lt {α lam : ℝ} (hα : 1 < α) (hlam : 1 < lam) :
    (α - 1)⁻¹ * (1 - (2 * Real.pi * lam) ^ ((1 - α) / 2) * Real.exp (-(1 - α) * boundsH lam)) <
      poissonTsallisEntropy α lam :=
  (mode_bound_gt_repaired_of_one_lt hα hlam).trans_le
    (poissonTsallisEntropy_ge_poissonMode_bound (zero_lt_one.trans hα) hα.ne'
      (zero_lt_one.trans hlam))

/-- Repaired continuous lower bound on `poissonSharmaMittalEntropy α β lam` (`0 < α`, `α ≠ 1`,
`β ∈ (0, 1)`, `1 < lam`). -/
theorem poissonSharmaMittalEntropy_gt_repaired_of_lt_one {α β lam : ℝ} (hα : 0 < α)
    (hα1 : α ≠ 1) (hβ : β ∈ Set.Ioo 0 1) (hlam : 1 < lam) :
    (1 - β)⁻¹ * ((2 * Real.pi * lam) ^ ((1 - β) / 2) * Real.exp (-(1 - β) * boundsH lam) - 1) <
      poissonSharmaMittalEntropy α β lam :=
  (mode_bound_gt_repaired_of_lt_one hβ hlam).trans_le
    (poissonSharmaMittalEntropy_ge_poissonMode_bound hα hα1 hβ.2.ne (zero_lt_one.trans hlam))
/-- Literal `exp (-boundsH lam)` lower bound on `poissonSharmaMittalEntropy α β lam` (`0 < α`,
`α ≠ 1`, `β ∈ (0, 1)`, `1 < lam`). -/
theorem poissonSharmaMittalEntropy_gt_literal_of_lt_one {α β lam : ℝ} (hα : 0 < α)
    (hα1 : α ≠ 1) (hβ : β ∈ Set.Ioo 0 1) (hlam : 1 < lam) :
    (1 - β)⁻¹ * ((2 * Real.pi * lam) ^ ((1 - β) / 2) * Real.exp (-boundsH lam) - 1) <
      poissonSharmaMittalEntropy α β lam :=
  (literal_lt_repaired_of_lt_one hβ hlam).trans
    (poissonSharmaMittalEntropy_gt_repaired_of_lt_one hα hα1 hβ hlam)
/-- Repaired continuous lower bound on `poissonSharmaMittalEntropy α β lam` (`0 < α`, `α ≠ 1`,
`1 < β`, `1 < lam`). -/
theorem poissonSharmaMittalEntropy_gt_repaired_of_one_lt {α β lam : ℝ} (hα : 0 < α)
    (hα1 : α ≠ 1) (hβ : 1 < β) (hlam : 1 < lam) :
    (β - 1)⁻¹ * (1 - (2 * Real.pi * lam) ^ ((1 - β) / 2) * Real.exp (-(1 - β) * boundsH lam)) <
      poissonSharmaMittalEntropy α β lam :=
  (mode_bound_gt_repaired_of_one_lt hβ hlam).trans_le
    (poissonSharmaMittalEntropy_ge_poissonMode_bound hα hα1 hβ.ne' (zero_lt_one.trans hlam))

private lemma poissonTsallisEntropy_le_poissonRenyiEntropy_of_one_lt {α lam : ℝ} (hα : 1 < α)
    (hlam : 0 < lam) : poissonTsallisEntropy α lam ≤ poissonRenyiEntropy α lam := by
  have hlog_le := Real.log_le_sub_one_of_pos (poissonPsi_pos (zero_lt_one.trans hα) hlam)
  have hts : poissonTsallisEntropy α lam = (α - 1)⁻¹ * (1 - poissonPsi α lam) := by
    rw [poissonTsallisEntropy_eq_poissonPsi, show 1 - α = -(α - 1) by ring, inv_neg]; ring
  have hren : poissonRenyiEntropy α lam = (α - 1)⁻¹ * (-Real.log (poissonPsi α lam)) := by
    rw [poissonRenyiEntropy_eq_log_poissonPsi, show 1 - α = -(α - 1) by ring, inv_neg]; ring
  rw [hts, hren]
  exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (sub_nonneg.mpr hα.le))

private lemma poissonSharmaMittalEntropy_le_poissonRenyiEntropy_of_one_lt {α β lam : ℝ}
    (hα : 0 < α) (hα1 : α ≠ 1) (hβ : 1 < β) (hlam : 0 < lam) :
    poissonSharmaMittalEntropy α β lam ≤ poissonRenyiEntropy α lam := by
  have hrpow_eq : poissonPsi α lam ^ ((1 - β) / (1 - α)) =
      Real.exp (-(β - 1) * poissonRenyiEntropy α lam) := by
    rw [Real.rpow_def_of_pos (poissonPsi_pos hα hlam), poissonRenyiEntropy_eq_log_poissonPsi]
    congr 1; field_simp [sub_ne_zero.mpr hα1.symm]; ring
  have hexp_ge := Real.add_one_le_exp (-(β - 1) * poissonRenyiEntropy α lam)
  have hsm_eq : poissonSharmaMittalEntropy α β lam =
      (β - 1)⁻¹ * (1 - Real.exp (-(β - 1) * poissonRenyiEntropy α lam)) := by
    rw [poissonSharmaMittalEntropy_eq_poissonPsi, hrpow_eq, show 1 - β = -(β - 1) by ring, inv_neg]
    ring
  rw [hsm_eq]
  have hβm1 : 0 < β - 1 := sub_pos.mpr hβ
  exact (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hβm1.le)).trans_eq
    (inv_mul_cancel_left₀ hβm1.ne' _)

private lemma poissonRenyiEntropy_le_poissonShannonEntropy_of_one_lt {α lam : ℝ} (hα : 1 < α)
    (hlam : 0 < lam) : poissonRenyiEntropy α lam ≤ poissonShannonEntropy lam := by
  have hp := isNonDegenDiscrete_poissonProb hlam
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hanti := InformationTheory.pmfRenyiEntropy_anti hp.toPMF (ENNReal.one_le_ofReal.mpr hα.le)
  dsimp only at hanti
  rw [pmfRenyiEntropy_toPMF hp hα_pos hα.ne' (summable_poissonProb_rpow hα_pos hlam),
    InformationTheory.pmfRenyiEntropy_one,
    pmfShannonEntropy_toPMF hp (summable_poissonProb_mul_log hlam),
    ← poissonRenyiEntropy_def, ← poissonShannonEntropy_def] at hanti
  exact (ENNReal.ofReal_le_ofReal_iff (poissonShannonEntropy_pos hlam).le).mp hanti

private lemma poissonShannonEntropy_two_lt_four : poissonShannonEntropy 2 < 4 := by
  have hsh := poissonShannonEntropy_lt_shannonUpperBound (by norm_num : (1 : ℝ) ≤ 2)
  rw [shannonUpperBound_def] at hsh
  have h4pi_lt : 2 * Real.pi * 2 < Real.exp 3 := by
    have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he2 : (7.29 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
    have he3 : Real.exp 3 = (Real.exp 1) ^ 2 * Real.exp 1 := by
      rw [← pow_succ, ← Real.exp_nat_mul]; norm_num
    rw [he3]; nlinarith [Real.pi_lt_d4]
  have hlog_lt : Real.log (2 * Real.pi * 2) < 3 := by
    have h := Real.log_lt_log (by positivity) h4pi_lt; rwa [Real.log_exp] at h
  linarith

private lemma four_lt_literal_bound_two_twenty_one_twentieths :
    (4 : ℝ) < ((21 / 20 : ℝ) - 1)⁻¹ *
      (1 - (2 * Real.pi * 2) ^ ((1 - (21 / 20 : ℝ)) / 2) * Real.exp (-boundsH 2)) := by
  have hh2 : (1 / 4 : ℝ) < boundsH 2 := by
    rw [boundsH_def, max_eq_right (by norm_num : (2 : ℝ) - 1 ≤ 1)]
    norm_num; linarith [Real.log_two_gt_d9]
  have hexp_neg_quarter : Real.exp (-1 / 4) ≤ 4 / 5 := by
    rw [show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by ring, Real.exp_neg]
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 5 / 4)
      (by linarith [Real.add_one_le_exp (1 / 4 : ℝ)] : (5 / 4 : ℝ) ≤ Real.exp (1 / 4))
    norm_num at this; exact this
  have hexp_lt : Real.exp (-boundsH 2) < 4 / 5 :=
    (Real.exp_lt_exp.mpr (by linarith : -boundsH 2 < -1 / 4)).trans_le hexp_neg_quarter
  have hrpow_lt : (2 * Real.pi * 2) ^ ((1 - (21 / 20 : ℝ)) / 2) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by nlinarith [Real.pi_gt_d4]) (by norm_num)
  have hrpow_pos : 0 < (2 * Real.pi * 2) ^ ((1 - (21 / 20 : ℝ)) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hprod_lt :
      (2 * Real.pi * 2) ^ ((1 - (21 / 20 : ℝ)) / 2) * Real.exp (-boundsH 2) < 4 / 5 := by
    nlinarith [Real.exp_pos (-boundsH 2)]
  rw [show ((21 / 20 : ℝ) - 1)⁻¹ = 20 by norm_num]; linarith

/-- Counterexample refuting the literal unexponentiated `exp (-boundsH lam)` lower bound on
`poissonTsallisEntropy α lam` when `1 < α` and `1 < lam` (`α = 21 / 20`, `lam = 2`). -/
theorem disprove_poissonTsallisEntropy_literal_lower_bound :
    ∃ α lam : ℝ, 1 < α ∧ 1 < lam ∧
      poissonTsallisEntropy α lam <
        (α - 1)⁻¹ * (1 - (2 * Real.pi * lam) ^ ((1 - α) / 2) * Real.exp (-boundsH lam)) := by
  refine ⟨21 / 20, 2, by norm_num, by norm_num, ?_⟩
  exact (((poissonTsallisEntropy_le_poissonRenyiEntropy_of_one_lt (by norm_num) two_pos).trans
    (poissonRenyiEntropy_le_poissonShannonEntropy_of_one_lt (by norm_num) two_pos)).trans_lt
      poissonShannonEntropy_two_lt_four).trans four_lt_literal_bound_two_twenty_one_twentieths
/-- Counterexample refuting the literal unexponentiated `exp (-boundsH lam)` lower bound on
`poissonSharmaMittalEntropy α β lam` when `0 < α`, `α ≠ 1`, `1 < β`, and `1 < lam`
(`α = 2`, `β = 21 / 20`, `lam = 2`). -/
theorem disprove_poissonSharmaMittalEntropy_literal_lower_bound :
    ∃ α β lam : ℝ, 0 < α ∧ α ≠ 1 ∧ 1 < β ∧ 1 < lam ∧
      poissonSharmaMittalEntropy α β lam <
        (β - 1)⁻¹ * (1 - (2 * Real.pi * lam) ^ ((1 - β) / 2) * Real.exp (-boundsH lam)) := by
  refine ⟨2, 21 / 20, 2, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  exact (((poissonSharmaMittalEntropy_le_poissonRenyiEntropy_of_one_lt two_pos (by norm_num)
    (by norm_num) two_pos).trans (poissonRenyiEntropy_le_poissonShannonEntropy_of_one_lt
      (by norm_num) two_pos)).trans_lt poissonShannonEntropy_two_lt_four).trans
        four_lt_literal_bound_two_twenty_one_twentieths

end Papers.arxiv_2411_16913

end
