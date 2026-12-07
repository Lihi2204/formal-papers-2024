module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipayan Banerjee, Alan Erera, Alejandro
   Toriello, "On Linear Threshold Policies for Continuous-Time Dynamic Yield Management",
   arXiv:2403.11443, https://arxiv.org/abs/2403.11443. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11443.CrossingTail
public import Papers.arxiv_2403_11443.StationaryBound

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.Floor

/-!
# Off-Line Regime Regret Bounds, Main Constant-Regret Theorem, and Asymptotic Corollaries

This module completes the two-class analysis of Banerjee, Erera, and Toriello (`arXiv:2403.11443v2`,
Sections 2, 2.3, 2.4, 2.5, and Appendices A.4–A.5), under standard Lean axioms:

- **Uniform floor-horizon bound**: combining floor subadditivity
  (`expectedFinalAbsPos_floor_le_add`) with the stationary bounds on and one unit below the
  `β`-line (`exists_bound_on_line_rescaled`, `exists_bound_one_below_rescaled`), we establish
  `exists_bound_floor_rescaled` and `exists_bound_floor`.
- **Uniform regret bounds across all regimes and main theorem**: above-line uniform regret bound
  (`exists_regret_bound_above_rescaled`, `exists_regret_bound_above`), below-line uniform regret
  bound (`exists_regret_bound_below_rescaled`, `exists_regret_bound_below`), and the main uniform
  constant-regret theorem across all horizons and scaling regimes
  (`exists_uniform_regret_bound_horizon`, `exists_uniform_regret_bound`, `tendsto_div_regret_zero`).
- **Exponential Poisson tail bounds and asymptotic zero-regret regimes**: upper and lower Chernoff
  tail bounds for `poissonMeasure` (`poissonMeasure_real_Ici_le_exp`,
  `poissonMeasure_real_Iic_le_exp`), quantitative crossing/hitting probability decay
  (`prob_cross_high_alpha_le`, `prob_hit_low_alpha_le`), and zero-regret limits for
  `α > lam₁ + lam₂` (`tendsto_prob_cross_high_alpha`, `tendsto_regret_high_alpha`) and
  `0 < α < lam₁` (`tendsto_prob_hit_low_alpha`, `tendsto_regret_low_alpha`).
- **Unknown-rate robustness**: exact support characterization
  `forall_mem_Icc_lt_beta_iff`, robust constant regret (`exists_uniform_regret_bound_of_mem_Icc`,
  and `robust_beta_example_22_33`).

## Main declarations

- `Papers.«arxiv-2403.11443».exists_bound_floor_rescaled`,
  `Papers.«arxiv-2403.11443».exists_bound_floor`.
- `Papers.«arxiv-2403.11443».exists_regret_bound_above_rescaled`,
  `Papers.«arxiv-2403.11443».exists_regret_bound_above`,
  `Papers.«arxiv-2403.11443».exists_regret_bound_below_rescaled`,
  `Papers.«arxiv-2403.11443».exists_regret_bound_below`,
  `Papers.«arxiv-2403.11443».exists_uniform_regret_bound_horizon`,
  `Papers.«arxiv-2403.11443».exists_uniform_regret_bound`,
  `Papers.«arxiv-2403.11443».tendsto_div_regret_zero`.
- `Papers.«arxiv-2403.11443».poissonMeasure_real_Ici_le_exp`,
  `Papers.«arxiv-2403.11443».poissonMeasure_real_Iic_le_exp`,
  `Papers.«arxiv-2403.11443».prob_cross_high_alpha_le`,
  `Papers.«arxiv-2403.11443».tendsto_prob_cross_high_alpha`,
  `Papers.«arxiv-2403.11443».tendsto_regret_high_alpha`,
  `Papers.«arxiv-2403.11443».prob_hit_low_alpha_le`,
  `Papers.«arxiv-2403.11443».tendsto_prob_hit_low_alpha`,
  `Papers.«arxiv-2403.11443».tendsto_regret_low_alpha`.
- `Papers.«arxiv-2403.11443».forall_mem_Icc_lt_beta_iff`,
  `Papers.«arxiv-2403.11443».exists_uniform_regret_bound_of_mem_Icc`,
  `Papers.«arxiv-2403.11443».robust_beta_example_22_33`.

## Source correspondence

- `_main.tex` (`arXiv:2403.11443v2`):
  - Section 2, Theorem `\ref{main}` (`_main.tex` lines 196–199, 417):
    `exists_uniform_regret_bound_horizon`, `exists_uniform_regret_bound`,
    `tendsto_div_regret_zero`.
  - Section 2.3 & Appendix `\ref{proof:unif_floor_bound}` (`_main.tex` lines 355–382, 762–817):
    `exists_bound_floor_rescaled`, `exists_bound_floor`, `exists_regret_bound_above_rescaled`,
    `exists_regret_bound_above`.
  - Section 2.3 & Appendix `\ref{proof:high_alpha_corollary}` (`_main.tex` lines 386–395,
    835–857): `poissonMeasure_real_Ici_le_exp`, `prob_cross_high_alpha_le`,
    `tendsto_prob_cross_high_alpha`, `tendsto_regret_high_alpha`.
  - Section 2.4 (`_main.tex` lines 401–424): `exists_regret_bound_below_rescaled`,
    `exists_regret_bound_below`, `poissonMeasure_real_Iic_le_exp`, `prob_hit_low_alpha_le`,
    `tendsto_prob_hit_low_alpha`, `tendsto_regret_low_alpha`.
  - Section 2.5 (`_main.tex` line 428): `forall_mem_Icc_lt_beta_iff`,
    `exists_uniform_regret_bound_of_mem_Icc`, `robust_beta_example_22_33`.

## Formalization notes

The continuous-to-integer crossing step in Appendix `\ref{proof:high_alpha_corollary}`
(`_main.tex` line 845) is formalized using the sharp shifted-grid repair `erratum_line845_repaired`
from `Papers/arxiv-2403.11443/Errata.lean`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2403_11443

/-! ### 1. Uniform Floor-Horizon Bound (`\ref{unif_floor_bound}`, Appendix A.4) -/

private theorem measureReal_le_one_prob {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (s : Set Ω) : P.real s ≤ 1 := by
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

private theorem regret_zero_inventory (p₁ p₂ : ℝ) (lam₁ lam₂ : ℝ≥0) (β : ℝ) (T : ℝ≥0) :
    regret p₁ p₂ lam₁ lam₂ β 0 T = 0 := by
  rw [regret_def]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hinv := (ltEvalList_invariants β T 0 (arrivalEvents ω.1 ω.2 T)).2.2.2.1
  have ha₁ : (ltEvalList β T ((0 : ℕ) : ℤ) (arrivalEvents ω.1 ω.2 T)).2.2.1 = 0 := by omega
  have ha₂ : (ltEvalList β T ((0 : ℕ) : ℤ) (arrivalEvents ω.1 ω.2 T)).2.2.2 = 0 := by omega
  dsimp only
  rw [hindsightRevenue_def, policyRevenue_def, hindsightOffline_def, hindsightOnline_def,
    ha₁, ha₂]
  simp

private theorem expectedFinalAbsPos_one_pos {lam₁ lam₂ : ℝ≥0}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    0 < expectedFinalAbsPos lam₁ lam₂ 1 1 1 := by
  let P := canonicalTwoClassMeasure lam₁ lam₂
  let E : Set (Measure ℝ≥0 × Measure ℝ≥0) :=
    {ω | arrivalCount ω.1 1 = 0 ∧ arrivalCount ω.2 1 = 0}
  have hM₁ := isPoissonRandomMeasure_fst_canonicalTwoClass lam₁ lam₂
  have hM₂ := isPoissonRandomMeasure_snd_canonicalTwoClass lam₁ lam₂
  have hind := indepFun_canonicalTwoClass lam₁ lam₂
  have hE_meas : MeasurableSet E :=
    ((measurableSet_singleton 0).preimage (hM₁.measurable_nat_count 1)).inter
      ((measurableSet_singleton 0).preimage (hM₂.measurable_nat_count 1))
  have hE_pos : 0 < P.real E := (erratum_line272_counterexample hlam₁ hlam₂).2.2.1
  have hle : ∀ ω, E.indicator (fun _ ↦ (1 : ℝ)) ω ≤ |(finalExtInv 1 ω.1 ω.2 1 1 : ℝ)| := by
    intro ω
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω, finalExtInv_one_of_arrivalCount_zero hω.1 hω.2]
      norm_num
    · rw [Set.indicator_of_notMem hω]
      exact abs_nonneg _
  have hint_ind : Integrable (E.indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hE_meas
  have hint_abs := integrable_abs_finalExtInv hM₁ hM₂ hind 1 1 1
  have hint_le : ∫ ω, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂P ≤ expectedFinalAbsPos lam₁ lam₂ 1 1 1 := by
    rw [expectedFinalAbsPos_def]
    exact integral_mono hint_ind hint_abs hle
  have hind_eq : ∫ ω, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂P = P.real E := by
    simpa using integral_indicator_const (1 : ℝ) hE_meas
  linarith

/-- Uniform expected final absolute inventory bound along the floor trajectory `(⌊s⌋₊, s)` in the
rescaled `β = 1` regime (`0 < lam₁ < 1 < lam₁ + lam₂`). -/
theorem exists_bound_floor_rescaled {lam₁ lam₂ : ℝ≥0}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlt₁ : (lam₁ : ℝ) < 1)
    (hgt : 1 < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) :
    ∃ η_hat : ℝ, 0 ≤ η_hat ∧
      (∀ s : ℝ≥0, expectedFinalAbsPos lam₁ lam₂ 1 (⌊(s : ℝ)⌋₊ : ℤ) s ≤ η_hat) ∧
      BddAbove (Set.range fun s : ℝ≥0 ↦ expectedFinalAbsPos lam₁ lam₂ 1 (⌊(s : ℝ)⌋₊ : ℤ) s) ∧
      (⨆ s : ℝ≥0, expectedFinalAbsPos lam₁ lam₂ 1 (⌊(s : ℝ)⌋₊ : ℤ) s) ≤ η_hat := by
  obtain ⟨η₀, hη₀_nn, hη₀, _⟩ :=
    exists_bound_on_line_rescaled (p₁ := 1) (p₂ := 0) le_rfl zero_le_one hlam₁ hlam₂ hlt₁ hgt
  obtain ⟨η₁, hη₁_nn, hη₁⟩ := exists_bound_one_below_rescaled hlam₁ hlam₂ hlt₁ hgt
  have hpt : ∀ s : ℝ≥0, expectedFinalAbsPos lam₁ lam₂ 1 (⌊(s : ℝ)⌋₊ : ℤ) s ≤ η₀ + η₁ := by
    intro s
    let m : ℕ := ⌊(s : ℝ)⌋₊
    have hm_le : (m : ℝ≥0) ≤ s := NNReal.coe_le_coe.mp (Nat.floor_le s.coe_nonneg)
    rcases eq_or_lt_of_le hm_le with heq | hlt
    · change expectedFinalAbsPos lam₁ lam₂ 1 (m : ℤ) s ≤ η₀ + η₁
      rw [← heq]
      linarith [hη₀ m]
    · have h1 : (s : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one (s : ℝ)
      have hceil : ⌈(s : ℝ)⌉₊ = m + 1 := by
        rw [Nat.ceil_eq_iff (by omega : m + 1 ≠ 0)]
        exact ⟨by simpa using (NNReal.coe_lt_coe.mpr hlt), by push_cast; exact h1.le⟩
      have hsub := expectedFinalAbsPos_floor_le_add hlt₁ lam₂ s
      change expectedFinalAbsPos lam₁ lam₂ 1 (m : ℤ) s ≤
          expectedFinalAbsPos lam₁ lam₂ 1 (m : ℤ) (m : ℝ≥0) +
            expectedFinalAbsPos lam₁ lam₂ 1 (m : ℤ) (⌈(s : ℝ)⌉₊ : ℝ≥0) at hsub
      rw [hceil] at hsub
      have hm_eq : (m : ℤ) = ((m + 1 : ℕ) : ℤ) - 1 := by omega
      have h2 : expectedFinalAbsPos lam₁ lam₂ 1 (m : ℤ) ((m + 1 : ℕ) : ℝ≥0) ≤ η₁ := by
        rw [hm_eq]
        exact hη₁ (m + 1)
      linarith [hη₀ m]
  refine ⟨η₀ + η₁, add_nonneg hη₀_nn hη₁_nn, hpt, ⟨η₀ + η₁, Set.forall_mem_range.mpr hpt⟩,
    ciSup_le hpt⟩

/-- Uniform expected final absolute inventory bound along the floor trajectory `(⌊s⌋₊, s / β)` (and
equivalently `(⌊β * t⌋₊, t)`) for any threshold slope `β ∈ (lam₁, lam₁ + lam₂)`. -/
theorem exists_bound_floor {lam₁ lam₂ β : ℝ≥0}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hβ₁ : (lam₁ : ℝ) < (β : ℝ)) (hβ₂ : (β : ℝ) < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) :
    ∃ η_hat : ℝ, 0 ≤ η_hat ∧
      (∀ s : ℝ≥0, expectedFinalAbsPos lam₁ lam₂ (β : ℝ) (⌊(s : ℝ)⌋₊ : ℤ) (s / β) ≤ η_hat) ∧
      (∀ t : ℝ≥0, expectedFinalAbsPos lam₁ lam₂ (β : ℝ) (⌊(β : ℝ) * (t : ℝ)⌋₊ : ℤ) t ≤ η_hat) ∧
      BddAbove
        (Set.range fun s : ℝ≥0 ↦ expectedFinalAbsPos lam₁ lam₂ (β : ℝ) (⌊(s : ℝ)⌋₊ : ℤ) (s / β)) ∧
      (⨆ s : ℝ≥0, expectedFinalAbsPos lam₁ lam₂ (β : ℝ) (⌊(s : ℝ)⌋₊ : ℤ) (s / β)) ≤ η_hat := by
  have hβ_pos : 0 < β := NNReal.coe_pos.mp (lt_trans (NNReal.coe_pos.mpr hlam₁) hβ₁)
  have hβ_posR : (0 : ℝ) < (β : ℝ) := hβ_pos
  obtain ⟨η_hat, hη_nn, hpt1, _, _⟩ := exists_bound_floor_rescaled
    (div_pos hlam₁ hβ_pos) (div_pos hlam₂ hβ_pos)
    (by rw [NNReal.coe_div, div_lt_one hβ_posR]; exact hβ₁)
    (by rw [NNReal.coe_add, NNReal.coe_div, NNReal.coe_div, ← add_div, one_lt_div hβ_posR]
        simpa [NNReal.coe_add] using hβ₂)
  have hpt : ∀ s : ℝ≥0,
      expectedFinalAbsPos lam₁ lam₂ (β : ℝ) (⌊(s : ℝ)⌋₊ : ℤ) (s / β) ≤ η_hat := fun s ↦ by
    rw [expectedFinalAbsPos_rescale lam₁ lam₂ β hβ_pos (⌊(s : ℝ)⌋₊ : ℤ) (s / β),
      mul_div_cancel₀ _ hβ_pos.ne']
    exact hpt1 s
  have hpt_t : ∀ t : ℝ≥0,
      expectedFinalAbsPos lam₁ lam₂ (β : ℝ) (⌊(β : ℝ) * (t : ℝ)⌋₊ : ℤ) t ≤ η_hat := fun t ↦ by
    have h := hpt (β * t)
    rwa [mul_div_cancel_left₀ t hβ_pos.ne', NNReal.coe_mul] at h
  exact ⟨η_hat, hη_nn, hpt, hpt_t, ⟨η_hat, Set.forall_mem_range.mpr hpt⟩, ciSup_le hpt⟩

/-! ### 2. Regret Bounds Above and Below the `β`-Line and Main Uniform Regret Theorem -/

/-- Uniform constant regret bound above the `1`-line (`β = 1`, `0 < lam₁ < 1 < lam₁ + lam₂`). -/
theorem exists_regret_bound_above_rescaled {p₁ p₂ : ℝ} (hp₂ : 0 ≤ p₂) (hp : p₂ ≤ p₁)
    {lam₁ lam₂ : ℝ≥0} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlt₁ : (lam₁ : ℝ) < 1)
    (hgt : 1 < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) :
    ∃ ρ_plus : ℝ, 0 ≤ ρ_plus ∧
      (∀ (n : ℕ) (T : ℝ≥0), (T : ℝ) < (n : ℝ) → regret p₁ p₂ lam₁ lam₂ 1 n T ≤ ρ_plus) ∧
      (∀ (n : ℕ) (α : ℝ≥0), 1 < α → regret p₁ p₂ lam₁ lam₂ 1 n ((n : ℝ≥0) / α) ≤ ρ_plus) := by
  have hp₁ : 0 ≤ p₁ := hp₂.trans hp
  obtain ⟨η_hat, hη_nn, hfloor, _, _⟩ := exists_bound_floor_rescaled hlam₁ hlam₂ hlt₁ hgt
  have hT : ∀ (n : ℕ) (T : ℝ≥0), (T : ℝ) < (n : ℝ) →
      regret p₁ p₂ lam₁ lam₂ 1 n T ≤ p₁ * η_hat := by
    intro n T hn
    have hcross := regret_above_le_mul_prob_cross hp₂ hp zero_lt_one
      (fun s _ ↦ by simpa only [one_mul] using hfloor s) (by simpa only [one_mul] using hn)
    exact hcross.trans (mul_le_of_le_one_right (mul_nonneg hp₁ hη_nn)
      (measureReal_le_one_prob (canonicalTwoClassMeasure lam₁ lam₂) _))
  refine ⟨p₁ * η_hat, mul_nonneg hp₁ hη_nn, hT, fun n α hα ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [regret_zero_inventory]
    exact mul_nonneg hp₁ hη_nn
  · refine hT n ((n : ℝ≥0) / α) ?_
    have hα_pos : (0 : ℝ) < (α : ℝ) := lt_trans zero_lt_one (NNReal.coe_lt_coe.mpr hα)
    rw [NNReal.coe_div, NNReal.coe_natCast, div_lt_iff₀ hα_pos]
    exact lt_mul_of_one_lt_right (Nat.cast_pos.mpr hn_pos) (NNReal.coe_lt_coe.mpr hα)

/-- Uniform constant regret bound above the `β`-line for any `β ∈ (lam₁, lam₁ + lam₂)`, valid both
for arbitrary `(n, T)` with `β * T < n` and for scaled horizons `T = n / α` with `β < α`. -/
theorem exists_regret_bound_above {p₁ p₂ : ℝ} (hp₂ : 0 ≤ p₂) (hp : p₂ ≤ p₁)
    {lam₁ lam₂ β : ℝ≥0} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hβ₁ : (lam₁ : ℝ) < (β : ℝ)) (hβ₂ : (β : ℝ) < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) :
    ∃ ρ_plus : ℝ, 0 ≤ ρ_plus ∧
      (∀ (n : ℕ) (T : ℝ≥0), (β : ℝ) * (T : ℝ) < (n : ℝ) →
        regret p₁ p₂ lam₁ lam₂ (β : ℝ) n T ≤ ρ_plus) ∧
      (∀ (n : ℕ) (α : ℝ≥0), β < α →
        regret p₁ p₂ lam₁ lam₂ (β : ℝ) n ((n : ℝ≥0) / α) ≤ ρ_plus) := by
  have hp₁ : 0 ≤ p₁ := hp₂.trans hp
  have hβ_pos : 0 < β := NNReal.coe_pos.mp (lt_trans (NNReal.coe_pos.mpr hlam₁) hβ₁)
  have hβ_posR : (0 : ℝ) < (β : ℝ) := hβ_pos
  obtain ⟨η_hat, hη_nn, _, hfloor_t, _, _⟩ := exists_bound_floor hlam₁ hlam₂ hβ₁ hβ₂
  have hT : ∀ (n : ℕ) (T : ℝ≥0), (β : ℝ) * (T : ℝ) < (n : ℝ) →
      regret p₁ p₂ lam₁ lam₂ (β : ℝ) n T ≤ p₁ * η_hat := by
    intro n T hn
    have hcross := regret_above_le_mul_prob_cross hp₂ hp hβ_posR (fun s _ ↦ hfloor_t s) hn
    exact hcross.trans (mul_le_of_le_one_right (mul_nonneg hp₁ hη_nn)
      (measureReal_le_one_prob (canonicalTwoClassMeasure lam₁ lam₂) _))
  refine ⟨p₁ * η_hat, mul_nonneg hp₁ hη_nn, hT, fun n α hα ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [regret_zero_inventory]
    exact mul_nonneg hp₁ hη_nn
  · refine hT n ((n : ℝ≥0) / α) ?_
    have hα_pos : (0 : ℝ) < (α : ℝ) := lt_trans hβ_posR (NNReal.coe_lt_coe.mpr hα)
    rw [NNReal.coe_div, NNReal.coe_natCast, ← mul_div_assoc, div_lt_iff₀ hα_pos,
      mul_comm (n : ℝ) (α : ℝ)]
    exact mul_lt_mul_of_pos_right (NNReal.coe_lt_coe.mpr hα) (Nat.cast_pos.mpr hn_pos)

/-- Uniform constant regret bound below the `1`-line (`β = 1`, `0 < lam₁ < 1 < lam₁ + lam₂`). -/
theorem exists_regret_bound_below_rescaled {p₁ p₂ : ℝ} (hp₂ : 0 ≤ p₂) (hp : p₂ ≤ p₁)
    {lam₁ lam₂ : ℝ≥0} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlt₁ : (lam₁ : ℝ) < 1)
    (hgt : 1 < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) :
    ∃ ρ_minus : ℝ, 0 ≤ ρ_minus ∧
      (∀ (n : ℕ) (T : ℝ≥0), (n : ℝ) < (T : ℝ) → regret p₁ p₂ lam₁ lam₂ 1 n T ≤ ρ_minus) ∧
      (∀ (n : ℕ) (α : ℝ≥0), 0 < α → α < 1 →
        regret p₁ p₂ lam₁ lam₂ 1 n ((n : ℝ≥0) / α) ≤ ρ_minus) := by
  have hp₁ : 0 ≤ p₁ := hp₂.trans hp
  obtain ⟨η₀, hη₀_nn, hon, _⟩ := exists_bound_on_line_rescaled hp₂ hp hlam₁ hlam₂ hlt₁ hgt
  have hT : ∀ (n : ℕ) (T : ℝ≥0), (n : ℝ) < (T : ℝ) →
      regret p₁ p₂ lam₁ lam₂ 1 n T ≤ p₁ * η₀ := by
    intro n T hn
    have hhit := regret_below_le_mul_prob_hit hp₂ hp zero_lt_one
      (fun m ↦ by simpa using hon m) (by simpa only [one_mul] using hn)
    exact hhit.trans (mul_le_of_le_one_right (mul_nonneg hp₁ hη₀_nn)
      (measureReal_le_one_prob (canonicalTwoClassMeasure lam₁ lam₂) _))
  refine ⟨p₁ * η₀, mul_nonneg hp₁ hη₀_nn, hT, fun n α hα₀ hα ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [regret_zero_inventory]
    exact mul_nonneg hp₁ hη₀_nn
  · refine hT n ((n : ℝ≥0) / α) ?_
    have hα_posR : (0 : ℝ) < (α : ℝ) := NNReal.coe_pos.mpr hα₀
    rw [NNReal.coe_div, NNReal.coe_natCast, lt_div_iff₀ hα_posR]
    exact mul_lt_of_lt_one_right (Nat.cast_pos.mpr hn_pos) (NNReal.coe_lt_coe.mpr hα)

/-- Uniform constant regret bound below the `β`-line for any `β ∈ (lam₁, lam₁ + lam₂)`, valid both
for arbitrary `(n, T)` with `n < β * T` and for scaled horizons `T = n / α` with `0 < α < β`. -/
theorem exists_regret_bound_below {p₁ p₂ : ℝ} (hp₂ : 0 ≤ p₂) (hp : p₂ ≤ p₁)
    {lam₁ lam₂ β : ℝ≥0} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hβ₁ : (lam₁ : ℝ) < (β : ℝ)) (hβ₂ : (β : ℝ) < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) :
    ∃ ρ_minus : ℝ, 0 ≤ ρ_minus ∧
      (∀ (n : ℕ) (T : ℝ≥0), (n : ℝ) < (β : ℝ) * (T : ℝ) →
        regret p₁ p₂ lam₁ lam₂ (β : ℝ) n T ≤ ρ_minus) ∧
      (∀ (n : ℕ) (α : ℝ≥0), 0 < α → α < β →
        regret p₁ p₂ lam₁ lam₂ (β : ℝ) n ((n : ℝ≥0) / α) ≤ ρ_minus) := by
  have hp₁ : 0 ≤ p₁ := hp₂.trans hp
  have hβ_pos : 0 < β := NNReal.coe_pos.mp (lt_trans (NNReal.coe_pos.mpr hlam₁) hβ₁)
  have hβ_posR : (0 : ℝ) < (β : ℝ) := hβ_pos
  obtain ⟨η₀, hη₀_nn, hon, _⟩ := exists_bound_on_line hp₂ hp hlam₁ hlam₂ hβ₁ hβ₂
  have hT : ∀ (n : ℕ) (T : ℝ≥0), (n : ℝ) < (β : ℝ) * (T : ℝ) →
      regret p₁ p₂ lam₁ lam₂ (β : ℝ) n T ≤ p₁ * η₀ := by
    intro n T hn
    have hhit := regret_below_le_mul_prob_hit hp₂ hp hβ_posR
      (fun m ↦ by simpa only [Real.toNNReal_coe] using hon m) hn
    exact hhit.trans (mul_le_of_le_one_right (mul_nonneg hp₁ hη₀_nn)
      (measureReal_le_one_prob (canonicalTwoClassMeasure lam₁ lam₂) _))
  refine ⟨p₁ * η₀, mul_nonneg hp₁ hη₀_nn, hT, fun n α hα₀ hα ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [regret_zero_inventory]
    exact mul_nonneg hp₁ hη₀_nn
  · refine hT n ((n : ℝ≥0) / α) ?_
    have hα_posR : (0 : ℝ) < (α : ℝ) := NNReal.coe_pos.mpr hα₀
    rw [NNReal.coe_div, NNReal.coe_natCast, ← mul_div_assoc, lt_div_iff₀ hα_posR,
      mul_comm (n : ℝ) (α : ℝ)]
    exact mul_lt_mul_of_pos_right (NNReal.coe_lt_coe.mpr hα) (Nat.cast_pos.mpr hn_pos)

/-- Uniform constant regret bound across all initial inventories `n : ℕ` and horizons `T : ℝ≥0`
whenever `0 ≤ p₂ ≤ p₁` and `β ∈ (lam₁, lam₁ + lam₂)`. -/
theorem exists_uniform_regret_bound_horizon {p₁ p₂ : ℝ} (hp₂ : 0 ≤ p₂) (hp : p₂ ≤ p₁)
    {lam₁ lam₂ β : ℝ≥0} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hβ₁ : (lam₁ : ℝ) < (β : ℝ)) (hβ₂ : (β : ℝ) < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) :
    ∃ ρ_hat : ℝ, 0 < ρ_hat ∧
      ∀ (n : ℕ) (T : ℝ≥0), regret p₁ p₂ lam₁ lam₂ (β : ℝ) n T ≤ ρ_hat := by
  have hβ_pos : 0 < β := NNReal.coe_pos.mp (lt_trans (NNReal.coe_pos.mpr hlam₁) hβ₁)
  have hβ_posR : (0 : ℝ) < (β : ℝ) := hβ_pos
  obtain ⟨η₀, _, _, hon_reg⟩ := exists_bound_on_line hp₂ hp hlam₁ hlam₂ hβ₁ hβ₂
  obtain ⟨ρ_plus, _, habove, _⟩ := exists_regret_bound_above hp₂ hp hlam₁ hlam₂ hβ₁ hβ₂
  obtain ⟨ρ_minus, _, hbelow, _⟩ := exists_regret_bound_below hp₂ hp hlam₁ hlam₂ hβ₁ hβ₂
  let ρ_hat : ℝ := max 1 (max (p₁ * η₀) (max ρ_plus ρ_minus))
  refine ⟨ρ_hat, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun n T ↦ ?_⟩
  rcases lt_trichotomy (n : ℝ) ((β : ℝ) * (T : ℝ)) with hlt | heq | hgt
  · exact (hbelow n T hlt).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · have hT_eq : T = (n : ℝ≥0) / β := by
      apply NNReal.eq
      rw [NNReal.coe_div, NNReal.coe_natCast, eq_div_iff hβ_posR.ne', mul_comm]
      exact heq.symm
    rw [hT_eq]
    exact (hon_reg n).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (habove n T hgt).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

/-- Main uniform constant-regret theorem: for `0 < p₂ < p₁`, `0 < lam₁`, `0 < lam₂`, and any linear
threshold slope `β ∈ (lam₁, lam₁ + lam₂)`, there exists a finite positive constant `ρ_hat`
(`ρ_hat = max ρ_eq (max ρ_plus ρ_minus)`) bounding `regret p₁ p₂ lam₁ lam₂ β n (n / α)` uniformly
over all `n : ℕ` and all `α > 0`. -/
theorem exists_uniform_regret_bound {p₁ p₂ : ℝ} (hp₂ : 0 < p₂) (hp : p₂ < p₁)
    {lam₁ lam₂ β : ℝ≥0} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hβ₁ : (lam₁ : ℝ) < (β : ℝ)) (hβ₂ : (β : ℝ) < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) :
    ∃ ρ_hat : ℝ, 0 < ρ_hat ∧
      ∀ (n : ℕ) (α : ℝ≥0), 0 < α → regret p₁ p₂ lam₁ lam₂ (β : ℝ) n ((n : ℝ≥0) / α) ≤ ρ_hat := by
  have hp₁_pos : 0 < p₁ := lt_trans hp₂ hp
  have hβ_pos : 0 < β := NNReal.coe_pos.mp (lt_trans (NNReal.coe_pos.mpr hlam₁) hβ₁)
  obtain ⟨η₀, _, hon_abs, hon_reg⟩ := exists_bound_on_line hp₂.le hp.le hlam₁ hlam₂ hβ₁ hβ₂
  obtain ⟨ρ_plus, _, _, habove⟩ := exists_regret_bound_above hp₂.le hp.le hlam₁ hlam₂ hβ₁ hβ₂
  obtain ⟨ρ_minus, _, _, hbelow⟩ := exists_regret_bound_below hp₂.le hp.le hlam₁ hlam₂ hβ₁ hβ₂
  have hη₀_pos : 0 < η₀ := by
    have h1 := hon_abs 1
    rw [Nat.cast_one, Nat.cast_one,
      expectedFinalAbsPos_rescale lam₁ lam₂ β hβ_pos 1 ((1 : ℝ≥0) / β),
      mul_div_cancel₀ _ hβ_pos.ne'] at h1
    exact lt_of_lt_of_le
      (expectedFinalAbsPos_one_pos (div_pos hlam₁ hβ_pos) (div_pos hlam₂ hβ_pos)) h1
  let ρ_eq : ℝ := p₁ * η₀
  let ρ_hat : ℝ := max ρ_eq (max ρ_plus ρ_minus)
  have hρ_pos : 0 < ρ_hat := lt_of_lt_of_le (mul_pos hp₁_pos hη₀_pos) (le_max_left _ _)
  refine ⟨ρ_hat, hρ_pos, fun n α hα₀ ↦ ?_⟩
  rcases lt_trichotomy α β with hlt | rfl | hgt
  · exact (hbelow n α hα₀ hlt).trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact (hon_reg n).trans (le_max_left _ _)
  · exact (habove n α hgt).trans ((le_max_left _ _).trans (le_max_right _ _))

/-- Asymptotic optimality (`regret / n → 0` as `n → ∞`) of any `β`-LT policy with
`β ∈ (lam₁, lam₁ + lam₂)` for every initial inventory-to-time ratio `α > 0`. -/
theorem tendsto_div_regret_zero {p₁ p₂ : ℝ} (hp₂ : 0 ≤ p₂) (hp : p₂ ≤ p₁)
    {lam₁ lam₂ β α : ℝ≥0} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hβ₁ : (lam₁ : ℝ) < (β : ℝ)) (hβ₂ : (β : ℝ) < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) :
    Tendsto (fun n : ℕ ↦ regret p₁ p₂ lam₁ lam₂ (β : ℝ) n ((n : ℝ≥0) / α) / (n : ℝ))
      atTop (𝓝 0) := by
  obtain ⟨ρ_hat, _, hbound⟩ :=
    exists_uniform_regret_bound_horizon hp₂ hp hlam₁ hlam₂ hβ₁ hβ₂
  have htend_upper : Tendsto (fun n : ℕ ↦ ρ_hat / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_upper
    (Filter.Eventually.of_forall fun n ↦ div_nonneg
      (regret_nonneg hp₂ hp lam₁ lam₂ (β : ℝ) n ((n : ℝ≥0) / α)) (Nat.cast_nonneg n)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  exact div_le_div_of_nonneg_right (hbound n ((n : ℝ≥0) / α)) hn_pos.le

/-! ### 3. Exponential Poisson Tail Bounds (`\eqref{eq:PoisTail}`) -/

private theorem two_mul_div_two_add_le_log {u : ℝ} (hu : 0 ≤ u) :
    2 * u / (2 + u) ≤ Real.log (1 + u) := by
  let auxfn : ℝ → ℝ := fun t ↦ Real.log (1 + t) - 2 * t / (2 + t)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt auxfn (t ^ 2 / ((1 + t) * (2 + t) ^ 2)) t := by
    intro t ht
    have ht0 : 0 ≤ t := ht
    have h1 : 0 < 1 + t := by linarith
    have h2 : 0 < 2 + t := by linarith
    have hd_log : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add (1 : ℝ)).log h1.ne'
    have hd_num : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have hd_den : HasDerivAt (fun s : ℝ ↦ 2 + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add (2 : ℝ)
    have hd_div := hd_num.div hd_den h2.ne'
    convert hd_log.sub hd_div using 1
    field_simp [h1.ne', h2.ne']
    ring
  have hcont : ContinuousOn auxfn (Set.Ici (0 : ℝ)) :=
    fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  have hmono : MonotoneOn auxfn (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
      (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht0 : 0 ≤ t := interior_subset ht
    rw [(hderiv t ht0).deriv]
    positivity
  have hle := hmono le_rfl hu hu
  dsimp only [auxfn] at hle
  simp only [add_zero, Real.log_one, mul_zero, zero_div, sub_zero] at hle
  linarith

private theorem poisson_upper_kl_bound {μ x : ℝ} (hμ : 0 < μ) (hx : 0 < x) :
    x - (μ + x) * Real.log (1 + x / μ) ≤ -x ^ 2 / (2 * (μ + x)) := by
  set u : ℝ := x / μ
  have hu_pos : 0 < u := div_pos hx hμ
  have hlog := two_mul_div_two_add_le_log hu_pos.le
  have h1 : (1 + u) * (2 * u / (2 + u)) ≤ (1 + u) * Real.log (1 + u) :=
    mul_le_mul_of_nonneg_left hlog (by linarith)
  have h2 : u ^ 2 / (2 + u) = (1 + u) * (2 * u / (2 + u)) - u := by
    have h2pos : (0 : ℝ) < 2 + u := by linarith
    field_simp [h2pos.ne']
    ring
  have h3 : u ^ 2 / (2 * (1 + u)) ≤ u ^ 2 / (2 + u) :=
    div_le_div_of_nonneg_left (sq_nonneg u) (by linarith) (by linarith)
  have hu_ineq : u - (1 + u) * Real.log (1 + u) ≤ -u ^ 2 / (2 * (1 + u)) := by
    rw [neg_div]
    linarith
  have hmul := mul_le_mul_of_nonneg_left hu_ineq hμ.le
  have hx_eq : μ * u = x := mul_div_cancel₀ x hμ.ne'
  have hμx_pos : 0 < μ + x := by linarith
  have h1u_pos : 0 < 1 + u := by linarith
  have lhs_eq : μ * (u - (1 + u) * Real.log (1 + u)) = x - (μ + x) * Real.log (1 + u) := by
    calc
      μ * (u - (1 + u) * Real.log (1 + u))
        = μ * u - (μ + μ * u) * Real.log (1 + u) := by ring
      _ = x - (μ + x) * Real.log (1 + u) := by rw [hx_eq]
  have rhs_eq : μ * (-u ^ 2 / (2 * (1 + u))) = -x ^ 2 / (2 * (μ + x)) := by
    dsimp [u]
    field_simp [hμ.ne', hμx_pos.ne', h1u_pos.ne']
  rwa [lhs_eq, rhs_eq] at hmul

private theorem poisson_lower_kl_bound {μ x : ℝ} (hx : 0 < x) (hxμ : x < μ) :
    -x - (μ - x) * Real.log (1 - x / μ) ≤ -x ^ 2 / (2 * μ) := by
  have hμ : 0 < μ := lt_trans hx hxμ
  set u : ℝ := x / μ
  have hu0 : 0 < u := div_pos hx hμ
  have hu1 : u < 1 := (div_lt_one hμ).mpr hxμ
  let ψ : ℝ → ℝ := fun t ↦ -t - (1 - t) * Real.log (1 - t) + t ^ 2 / 2
  have hderiv : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt ψ (Real.log (1 - t) + t) t := by
    intro t ht
    have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
    have hd1 : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := (hasDerivAt_id t).neg
    have hd_sub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
    have hd_log : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) ((-1) / (1 - t)) t :=
      hd_sub.log ht1.ne'
    have hd_prod : HasDerivAt (fun s : ℝ ↦ (1 - s) * Real.log (1 - s))
        ((-1) * Real.log (1 - t) + (1 - t) * ((-1) / (1 - t))) t := hd_sub.mul hd_log
    have hd_sq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) (2 * t / 2) t := by
      simpa using ((hasDerivAt_pow 2 t).div_const (2 : ℝ))
    convert (hd1.sub hd_prod).add hd_sq using 1
    field_simp [ht1.ne']
    ring
  have hcont : ContinuousOn ψ (Set.Ico (0 : ℝ) 1) :=
    fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  have hanti : AntitoneOn ψ (Set.Ico (0 : ℝ) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ico 0 1) hcont
      (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht_mem : t ∈ Set.Ico (0 : ℝ) 1 := interior_subset ht
    rw [(hderiv t ht_mem).deriv]
    have hle_exp : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
    have hlog_le : Real.log (1 - t) ≤ -t :=
      (Real.log_le_iff_le_exp (sub_pos.mpr ht_mem.2)).mpr hle_exp
    linarith
  have hle := hanti ⟨le_rfl, zero_lt_one⟩ ⟨hu0.le, hu1⟩ hu0.le
  dsimp only [ψ] at hle
  simp only [neg_zero, sub_zero, Real.log_one, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, add_zero] at hle
  have hu_ineq : -u - (1 - u) * Real.log (1 - u) ≤ -u ^ 2 / 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hu_ineq hμ.le
  have hx_eq : μ * u = x := mul_div_cancel₀ x hμ.ne'
  have lhs_eq : μ * (-u - (1 - u) * Real.log (1 - u)) = -x - (μ - x) * Real.log (1 - u) := by
    calc
      μ * (-u - (1 - u) * Real.log (1 - u))
        = -(μ * u) - (μ - μ * u) * Real.log (1 - u) := by ring
      _ = -x - (μ - x) * Real.log (1 - u) := by rw [hx_eq]
  have rhs_eq : μ * (-u ^ 2 / 2) = -x ^ 2 / (2 * μ) := by
    dsimp [u]
    field_simp [hμ.ne']
  rwa [lhs_eq, rhs_eq] at hmul

/-- Exponential Chernoff upper tail bound for `poissonMeasure`: for every rate `μ : ℝ≥0` and
deviation `x > 0`,
`(poissonMeasure μ).real {k : ℕ | (μ : ℝ) + x ≤ (k : ℝ)} ≤
  Real.exp (-x ^ 2 / (2 * ((μ : ℝ) + x)))`. -/
theorem poissonMeasure_real_Ici_le_exp (μ : ℝ≥0) {x : ℝ} (hx : 0 < x) :
    (poissonMeasure μ).real {k : ℕ | (μ : ℝ) + x ≤ (k : ℝ)} ≤
      Real.exp (-x ^ 2 / (2 * ((μ : ℝ) + x))) := by
  let S : Set ℕ := {k : ℕ | (μ : ℝ) + x ≤ (k : ℝ)}
  have hS_meas : MeasurableSet S := MeasurableSet.of_discrete
  rcases eq_or_ne μ 0 with rfl | hμ0
  · have hnot0 : (0 : ℕ) ∉ S := by
      simp only [S, Set.mem_ofPred_eq, NNReal.coe_zero, zero_add, Nat.cast_zero, not_le]
      exact hx
    rw [poissonMeasure_zero, measureReal_def, Measure.dirac_apply' 0 hS_meas,
      Set.indicator_of_notMem hnot0, ENNReal.toReal_zero]
    exact (Real.exp_pos _).le
  · have hμ_pos : (0 : ℝ) < (μ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hμ0)
    let z : ℝ := 1 + x / (μ : ℝ)
    have hz1 : 1 < z := lt_add_of_pos_right 1 (div_pos hx hμ_pos)
    have hz_pos : 0 < z := lt_trans zero_lt_one hz1
    have hlog_pos : 0 < Real.log z := Real.log_pos hz1
    have hlin := lintegral_ofReal_poissonMeasure (f := fun k : ℕ ↦ z ^ k)
      (fun k ↦ pow_nonneg hz_pos.le k) μ (hasSum_pow_poissonMeasure μ z)
    have hzm1 : (z - 1) * (μ : ℝ) = x := by dsimp [z]; field_simp [hμ_pos.ne']; ring
    rw [hzm1] at hlin
    let c : ℝ := Real.exp (((μ : ℝ) + x) * Real.log z)
    have hc_pos : 0 < c := Real.exp_pos _
    have hpt : ∀ k : ℕ, S.indicator (fun _ ↦ ENNReal.ofReal c) k ≤ ENNReal.ofReal (z ^ k) := by
      intro k
      by_cases hk : k ∈ S
      · rw [Set.indicator_of_mem hk]
        refine ENNReal.ofReal_le_ofReal ?_
        have hzk : z ^ k = Real.exp ((k : ℝ) * Real.log z) := by
          rw [Real.exp_nat_mul, Real.exp_log hz_pos]
        rw [hzk]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk hlog_pos.le)
      · rw [Set.indicator_of_notMem hk]
        exact zero_le
    have hmarkov_enn : ENNReal.ofReal c * poissonMeasure μ S ≤ ENNReal.ofReal (Real.exp x) := by
      calc
        ENNReal.ofReal c * poissonMeasure μ S
          = ∫⁻ k, S.indicator (fun _ ↦ ENNReal.ofReal c) k ∂poissonMeasure μ :=
              (lintegral_indicator_const hS_meas (ENNReal.ofReal c)).symm
        _ ≤ ∫⁻ k, ENNReal.ofReal (z ^ k) ∂poissonMeasure μ := lintegral_mono hpt
        _ = ENNReal.ofReal (Real.exp x) := hlin
    have hmarkov_real : c * (poissonMeasure μ).real S ≤ Real.exp x := by
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov_enn
      rwa [ENNReal.toReal_ofReal (Real.exp_pos x).le, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hc_pos.le, ← measureReal_def] at hto
    have hprob_le : (poissonMeasure μ).real S ≤ Real.exp (x - ((μ : ℝ) + x) * Real.log z) := by
      rw [Real.exp_sub, div_eq_inv_mul]
      exact (le_inv_mul_iff₀ hc_pos).mpr hmarkov_real
    exact hprob_le.trans (Real.exp_le_exp.mpr (poisson_upper_kl_bound hμ_pos hx))

/-- Exponential Chernoff lower tail bound for `poissonMeasure`: for every rate `μ : ℝ≥0` and
deviation `0 < x ≤ μ`,
`(poissonMeasure μ).real {k : ℕ | (k : ℝ) ≤ (μ : ℝ) - x} ≤ Real.exp (-x ^ 2 / (2 * (μ : ℝ)))`. -/
theorem poissonMeasure_real_Iic_le_exp (μ : ℝ≥0) {x : ℝ} (hx : 0 < x) (hxμ : x ≤ (μ : ℝ)) :
    (poissonMeasure μ).real {k : ℕ | (k : ℝ) ≤ (μ : ℝ) - x} ≤
      Real.exp (-x ^ 2 / (2 * (μ : ℝ))) := by
  have hμ_pos : (0 : ℝ) < (μ : ℝ) := lt_of_lt_of_le hx hxμ
  let S : Set ℕ := {k : ℕ | (k : ℝ) ≤ (μ : ℝ) - x}
  have hS_meas : MeasurableSet S := MeasurableSet.of_discrete
  rcases eq_or_lt_of_le hxμ with rfl | hlt
  · have hS0 : S = {0} := by
      ext k
      simp only [S, Set.mem_ofPred_eq, sub_self, Set.mem_singleton_iff]
      exact ⟨fun h ↦ by exact_mod_cast le_antisymm h (Nat.cast_nonneg k), fun h ↦ by simp [h]⟩
    change (poissonMeasure μ).real S ≤ _
    rw [hS0, poissonMeasure_real_singleton_zero]
    refine Real.exp_le_exp.mpr ?_
    have hdiv : -(μ : ℝ) ^ 2 / (2 * (μ : ℝ)) = -(μ : ℝ) / 2 := by
      field_simp [hμ_pos.ne']
    rw [hdiv]
    linarith
  · let z : ℝ := 1 - x / (μ : ℝ)
    have hz_lt1 : z < 1 := sub_lt_self 1 (div_pos hx hμ_pos)
    have hz_pos : 0 < z := sub_pos.mpr ((div_lt_one hμ_pos).mpr hlt)
    have hlog_neg : Real.log z < 0 := Real.log_neg hz_pos hz_lt1
    have hlin := lintegral_ofReal_poissonMeasure (f := fun k : ℕ ↦ z ^ k)
      (fun k ↦ pow_nonneg hz_pos.le k) μ (hasSum_pow_poissonMeasure μ z)
    have hzm1 : (z - 1) * (μ : ℝ) = -x := by dsimp [z]; field_simp [hμ_pos.ne']; ring
    rw [hzm1] at hlin
    let c : ℝ := Real.exp (((μ : ℝ) - x) * Real.log z)
    have hc_pos : 0 < c := Real.exp_pos _
    have hpt : ∀ k : ℕ, S.indicator (fun _ ↦ ENNReal.ofReal c) k ≤ ENNReal.ofReal (z ^ k) := by
      intro k
      by_cases hk : k ∈ S
      · rw [Set.indicator_of_mem hk]
        refine ENNReal.ofReal_le_ofReal ?_
        have hzk : z ^ k = Real.exp ((k : ℝ) * Real.log z) := by
          rw [Real.exp_nat_mul, Real.exp_log hz_pos]
        rw [hzk]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hk hlog_neg.le)
      · rw [Set.indicator_of_notMem hk]
        exact zero_le
    have hmarkov_enn : ENNReal.ofReal c * poissonMeasure μ S ≤ ENNReal.ofReal (Real.exp (-x)) := by
      calc
        ENNReal.ofReal c * poissonMeasure μ S
          = ∫⁻ k, S.indicator (fun _ ↦ ENNReal.ofReal c) k ∂poissonMeasure μ :=
              (lintegral_indicator_const hS_meas (ENNReal.ofReal c)).symm
        _ ≤ ∫⁻ k, ENNReal.ofReal (z ^ k) ∂poissonMeasure μ := lintegral_mono hpt
        _ = ENNReal.ofReal (Real.exp (-x)) := hlin
    have hmarkov_real : c * (poissonMeasure μ).real S ≤ Real.exp (-x) := by
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov_enn
      rwa [ENNReal.toReal_ofReal (Real.exp_pos (-x)).le, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hc_pos.le, ← measureReal_def] at hto
    have hprob_le : (poissonMeasure μ).real S ≤ Real.exp (-x - ((μ : ℝ) - x) * Real.log z) := by
      rw [Real.exp_sub, div_eq_inv_mul]
      exact (le_inv_mul_iff₀ hc_pos).mpr hmarkov_real
    exact hprob_le.trans (Real.exp_le_exp.mpr (poisson_lower_kl_bound hx hlt))

/-! ### 4. Asymptotic Zero-Regret Corollaries
(`\ref{high_alpha_corollary}`, `\ref{low_alpha_corollary}`) -/

private theorem sq_div_two_le_exp_of_nonneg {y : ℝ} (hy : 0 ≤ y) :
    y ^ 2 / 2 ≤ Real.exp y := by
  let q : ℝ → ℝ := fun t ↦ Real.exp t - (1 + t + t ^ 2 / 2)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt q (Real.exp t - (1 + t)) t := by
    intro t _
    have hd_exp : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
    have hd_lin : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add (1 : ℝ)
    have hd_sq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) (2 * t / 2) t := by
      simpa using ((hasDerivAt_pow 2 t).div_const (2 : ℝ))
    convert hd_exp.sub (hd_lin.add hd_sq) using 1
    ring
  have hcont : ContinuousOn q (Set.Ici (0 : ℝ)) :=
    fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  have hmono : MonotoneOn q (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
      (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(hderiv t (interior_subset ht)).deriv]
    linarith [Real.add_one_le_exp t]
  have hle := hmono le_rfl hy hy
  dsimp only [q] at hle
  simp only [Real.exp_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_self] at hle
  linarith

private theorem tendsto_nat_mul_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.exp (-c * (n : ℝ))) atTop (𝓝 0) := by
  have htend_inv : Tendsto (fun n : ℕ ↦ (2 / c ^ 2) * (1 / ((n : ℝ) + 1)) * 2) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 / c ^ 2)).mul_const (2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_inv
    (Filter.Eventually.of_forall fun n ↦ mul_nonneg (Nat.cast_nonneg n) (Real.exp_pos _).le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcn_pos : 0 < c * (n : ℝ) := mul_pos hc hn_pos
  have hexp_ge := sq_div_two_le_exp_of_nonneg hcn_pos.le
  have hsq_pos : 0 < (c * (n : ℝ)) ^ 2 / 2 := by positivity
  have h1 : (n : ℝ) * Real.exp (-c * (n : ℝ)) ≤ (n : ℝ) / ((c * (n : ℝ)) ^ 2 / 2) := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hn_pos.le hsq_pos hexp_ge
  have h2 : (n : ℝ) / ((c * (n : ℝ)) ^ 2 / 2) = (2 / c ^ 2) * (1 / (n : ℝ)) := by
    field_simp [hc.ne', hn_pos.ne']
  have h3 : 1 / (n : ℝ) ≤ (1 / ((n : ℝ) + 1)) * 2 := by
    rw [one_div_mul_eq_div, div_le_div_iff₀ hn_pos (by positivity)]
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [h2] at h1
  exact h1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h3 (by positivity))

private theorem raw_le_samplePath_all (β : ℝ) (n : ℕ) (μ₁ μ₂ : Measure ℝ≥0) (T t : ℝ≥0) :
    (n : ℤ) - ((arrivalCount μ₁ (T - t) : ℤ) + (arrivalCount μ₂ (T - t) : ℤ)) ≤
      samplePath β n μ₁ μ₂ T t := by
  have hfold : ∀ events : List (ℝ≥0 × Bool),
      (n : ℤ) - (events.length : ℤ) ≤ (events.foldl (ltStep β T) (n, (n : ℤ), 0, 0)).2.1 := by
    intro events
    induction events using List.reverseRecOn with
    | nil => simp
    | append_singleton xs ev ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
        List.length_singleton]
      generalize xs.foldl (ltStep β T) (n, (n : ℤ), 0, 0) = st at ih ⊢
      rcases st with ⟨p, z, a₁, a₂⟩; rcases ev with ⟨v, b⟩; dsimp only at ih; rw [ltStep_def]
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        (split_ifs <;> dsimp only <;> omega)
  have hlen : (arrivalEvents μ₁ μ₂ (T - t)).length =
      arrivalCount μ₁ (T - t) + arrivalCount μ₂ (T - t) := by
    rw [arrivalEvents_def, List.length_mergeSort, List.length_append, offlineEvents_def,
      onlineEvents_def, List.length_map, List.length_range, List.length_map, List.length_range]
  rw [samplePath_def, ltEvalList_def, Int.toNat_natCast, ← Nat.cast_add, ← hlen]
  exact hfold _

private theorem samplePath_le_sub_offline (β : ℝ) (n : ℕ) (μ₁ μ₂ : Measure ℝ≥0) (T t : ℝ≥0) :
    samplePath β n μ₁ μ₂ T t ≤ (n : ℤ) - (arrivalCount μ₁ (T - t) : ℤ) := by
  have hfold : ∀ events : List (ℝ≥0 × Bool),
      (events.foldl (ltStep β T) (n, (n : ℤ), 0, 0)).2.1 ≤
        (n : ℤ) - ((events.filter (fun ev ↦ ev.2)).length : ℤ) := by
    intro events
    induction events using List.reverseRecOn with
    | nil => simp
    | append_singleton xs ev ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.filter_append,
        List.length_append]
      generalize xs.foldl (ltStep β T) (n, (n : ℤ), 0, 0) = st at ih ⊢
      rcases st with ⟨p, z, a₁, a₂⟩; rcases ev with ⟨v, b⟩; dsimp only at ih; rw [ltStep_def]
      cases b
      · have hf0 : ([(v, false)].filter (fun x ↦ x.2)).length = 0 := by simp
        rw [hf0, add_zero]
        simp only [Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> dsimp only <;> omega
      · have hf1 : ([(v, true)].filter (fun x ↦ x.2)).length = 1 := by simp
        rw [hf1]
        simp only [↓reduceIte]
        split_ifs <;> dsimp only <;> omega
  have hlen : ((arrivalEvents μ₁ μ₂ (T - t)).filter (fun ev ↦ ev.2)).length =
      arrivalCount μ₁ (T - t) := by
    have hperm := (List.mergeSort_perm (offlineEvents μ₁ (T - t) ++ onlineEvents μ₂ (T - t))
      (fun a b ↦ decide (a.1 ≤ b.1))).filter (fun ev ↦ ev.2)
    rw [arrivalEvents_def, hperm.length_eq, List.filter_append]
    have hf1 : (offlineEvents μ₁ (T - t)).filter (fun ev ↦ ev.2) = offlineEvents μ₁ (T - t) := by
      rw [List.filter_eq_self]; rintro ev hev
      rw [offlineEvents_def, List.mem_map] at hev; rcases hev with ⟨_, _, rfl⟩; rfl
    have hf2 : (onlineEvents μ₂ (T - t)).filter (fun ev ↦ ev.2) = [] := by
      rw [List.filter_eq_nil_iff]; rintro ev hev
      rw [onlineEvents_def, List.mem_map] at hev; rcases hev with ⟨_, _, rfl⟩; simp
    rw [hf1, hf2, List.append_nil, offlineEvents_def, List.length_map, List.length_range]
  rw [samplePath_def, ltEvalList_def, Int.toNat_natCast, ← hlen]
  exact hfold _

private theorem cross_imp_shifted_grid {μ₁ μ₂ : Measure ℝ≥0} (hcfg : IsSimpleDisjointConfig μ₁ μ₂)
    {lam₁ lam₂ α : ℝ≥0} {β : ℝ} (hβ₂ : β ≤ ((lam₁ + lam₂ : ℝ≥0) : ℝ)) (hα : 0 < α) (n : ℕ)
    (hcross : ∃ t ∈ Set.Icc (0 : ℝ≥0) ((n : ℝ≥0) / α),
      (samplePath β n μ₁ μ₂ ((n : ℝ≥0) / α) t : ℝ) < β * (t : ℝ)) :
    ∃ k ∈ Finset.range n,
      (n : ℝ) - ((arrivalCount μ₁ (((n - k : ℕ) : ℝ≥0) / α) : ℝ) +
        (arrivalCount μ₂ (((n - k : ℕ) : ℝ≥0) / α) : ℝ)) <
      (((lam₁ + lam₂ : ℝ≥0) / α : ℝ≥0) : ℝ) * ((k : ℝ) + 1) := by
  let r : ℝ≥0 := lam₁ + lam₂
  let μ₁' := scaleMeasure μ₁ α
  let μ₂' := scaleMeasure μ₂ α
  have hcfg' := isSimpleDisjointConfig_scaleMeasure hcfg hα
  let : IsLocallyFiniteMeasure μ₁' := hcfg'.1
  let : IsLocallyFiniteMeasure μ₂' := hcfg'.2.1
  have hαR : (0 : ℝ) < (α : ℝ) := NNReal.coe_pos.mpr hα
  obtain ⟨t, ⟨_, ht_le⟩, hlt⟩ := hcross
  have hraw : (n : ℝ) - ((arrivalCount μ₁ ((n : ℝ≥0) / α - t) : ℝ) +
      (arrivalCount μ₂ ((n : ℝ≥0) / α - t) : ℝ)) < (r : ℝ) * (t : ℝ) := by
    have hle : (n : ℝ) - ((arrivalCount μ₁ ((n : ℝ≥0) / α - t) : ℝ) +
        (arrivalCount μ₂ ((n : ℝ≥0) / α - t) : ℝ)) ≤
        (samplePath β n μ₁ μ₂ ((n : ℝ≥0) / α) t : ℝ) := by
      exact_mod_cast raw_le_samplePath_all β n μ₁ μ₂ ((n : ℝ≥0) / α) t
    have hβr : β * (t : ℝ) ≤ (r : ℝ) * (t : ℝ) := mul_le_mul_of_nonneg_right hβ₂ t.coe_nonneg
    linarith
  let s : ℝ≥0 := α * t
  have hs_le : s ≤ (n : ℝ≥0) := by
    calc
      α * t ≤ α * ((n : ℝ≥0) / α) := mul_le_mul_of_nonneg_left ht_le α.coe_nonneg
      _ = (n : ℝ≥0) := mul_div_cancel₀ _ hα.ne'
  have hsub_eq : (n : ℝ≥0) - (s : ℝ).toNNReal = α * ((n : ℝ≥0) / α - t) := by
    rw [Real.toNNReal_coe]
    apply NNReal.eq
    simp only [s, NNReal.coe_sub hs_le, NNReal.coe_mul, NNReal.coe_sub ht_le, NNReal.coe_div,
      NNReal.coe_natCast]
    field_simp [hαR.ne']
  have hcont : ∃ sR ∈ Set.Icc (0 : ℝ) (n : ℝ),
      (n : ℝ) - ((arrivalCount μ₁' ((n : ℝ≥0) - sR.toNNReal) : ℝ) +
        (arrivalCount μ₂' ((n : ℝ≥0) - sR.toNNReal) : ℝ)) < ((r / α : ℝ≥0) : ℝ) * sR := by
    refine ⟨(s : ℝ), ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs_le⟩, ?_⟩
    rw [hsub_eq, arrivalCount_scaleMeasure μ₁ hα, arrivalCount_scaleMeasure μ₂ hα]
    have hmul : ((r / α : ℝ≥0) : ℝ) * (s : ℝ) = (r : ℝ) * (t : ℝ) := by
      dsimp [s]; field_simp [hαR.ne']
    rwa [hmul]
  obtain ⟨k, hk, hk_lt⟩ := erratum_line845_repaired (μ₁ := μ₁') (μ₂ := μ₂') n (r / α) hcont
  refine ⟨k, hk, ?_⟩
  have hk_lt_n : k < n := Finset.mem_range.mp hk
  have hnk_eq : (n : ℝ≥0) - (k : ℝ≥0) = α * (((n - k : ℕ) : ℝ≥0) / α) := by
    rw [mul_div_cancel₀ _ hα.ne']
    apply NNReal.coe_injective
    simp
  rwa [hnk_eq, arrivalCount_scaleMeasure μ₁ hα, arrivalCount_scaleMeasure μ₂ hα] at hk_lt

private theorem hasLaw_total_arrivalCount (lam₁ lam₂ u : ℝ≥0) :
    HasLaw (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦ arrivalCount ω.1 u + arrivalCount ω.2 u)
      (poissonMeasure ((lam₁ + lam₂) * u)) (canonicalTwoClassMeasure lam₁ lam₂) := by
  have hM₁ := isPoissonRandomMeasure_fst_canonicalTwoClass lam₁ lam₂
  have hM₂ := isPoissonRandomMeasure_snd_canonicalTwoClass lam₁ lam₂
  have h1 := hasLaw_arrivalCount hM₁ u
  have h2 := hasLaw_arrivalCount hM₂ u
  have hind : IndepFun (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦ arrivalCount ω.1 u)
      (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦ arrivalCount ω.2 u)
      (canonicalTwoClassMeasure lam₁ lam₂) :=
    (indepFun_canonicalTwoClass lam₁ lam₂).comp
      ((Measure.measurable_coe measurableSet_Ioc).ennreal_toNNReal.nat_floor)
      ((Measure.measurable_coe measurableSet_Ioc).ennreal_toNNReal.nat_floor)
  convert (hind.hasLaw_add_poissonMeasure h1 h2) using 1
  rw [add_mul]

private theorem measureReal_biUnion_finset_le {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : Finset ι) (A : ι → Set Ω) :
    P.real (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, P.real (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have hun : (⋃ i ∈ insert a t, A i) = A a ∪ ⋃ i ∈ t, A i := by
      ext x
      simp [Finset.mem_insert]
    rw [hun, Finset.sum_insert hat]
    linarith [measureReal_union_le (μ := P) (A a) (⋃ i ∈ t, A i), ih]

/-- Quantitative repaired upper bound on the `β`-line crossing probability when
`α > lam₁ + lam₂`: for `r' = (lam₁ + lam₂) / α` and `δ = 1 - r' > 0`, whenever `r' < δ * n`,
the probability of crossing strictly below `β * t` on `[0, n / α]` is at most
`n * exp (-(δ * n - r') ^ 2 / (2 * n))`. -/
theorem prob_cross_high_alpha_le {lam₁ lam₂ β α : ℝ≥0}
    (hβ₂ : (β : ℝ) ≤ ((lam₁ + lam₂ : ℝ≥0) : ℝ))
    (hα : ((lam₁ + lam₂ : ℝ≥0) : ℝ) < (α : ℝ)) {n : ℕ}
    (hn : ((lam₁ + lam₂ : ℝ≥0) : ℝ) / (α : ℝ) <
      (1 - ((lam₁ + lam₂ : ℝ≥0) : ℝ) / (α : ℝ)) * (n : ℝ)) :
    (canonicalTwoClassMeasure lam₁ lam₂).real
        {ω | ∃ t ∈ Set.Icc (0 : ℝ≥0) ((n : ℝ≥0) / α),
          (samplePath (β : ℝ) n ω.1 ω.2 ((n : ℝ≥0) / α) t : ℝ) < (β : ℝ) * (t : ℝ)} ≤
      (n : ℝ) * Real.exp
        (-((1 - ((lam₁ + lam₂ : ℝ≥0) : ℝ) / (α : ℝ)) * (n : ℝ) -
            ((lam₁ + lam₂ : ℝ≥0) : ℝ) / (α : ℝ)) ^ 2 / (2 * (n : ℝ))) := by
  let P := canonicalTwoClassMeasure lam₁ lam₂
  let r : ℝ≥0 := lam₁ + lam₂
  have hα_posR : (0 : ℝ) < (α : ℝ) := lt_of_le_of_lt r.coe_nonneg hα
  have hα_pos : 0 < α := NNReal.coe_pos.mp hα_posR
  let r' : ℝ := (r : ℝ) / (α : ℝ)
  let δ : ℝ := 1 - r'
  have hr'_nn : 0 ≤ r' := div_nonneg r.coe_nonneg hα_posR.le
  have hx_pos : 0 < δ * (n : ℝ) - r' := sub_pos.mpr hn
  have hn_posR : (0 : ℝ) < (n : ℝ) := by
    have hδ_pos : 0 < δ := sub_pos.mpr ((div_lt_one hα_posR).mpr hα)
    exact pos_of_mul_pos_right (lt_of_le_of_lt hr'_nn hn) hδ_pos.le
  let Cross : Set (Measure ℝ≥0 × Measure ℝ≥0) :=
    {ω | ∃ t ∈ Set.Icc (0 : ℝ≥0) ((n : ℝ≥0) / α),
      (samplePath (β : ℝ) n ω.1 ω.2 ((n : ℝ≥0) / α) t : ℝ) < (β : ℝ) * (t : ℝ)}
  let Ak : ℕ → Set (Measure ℝ≥0 × Measure ℝ≥0) := fun k ↦
    {ω | (n : ℝ) - ((arrivalCount ω.1 (((n - k : ℕ) : ℝ≥0) / α) : ℝ) +
      (arrivalCount ω.2 (((n - k : ℕ) : ℝ≥0) / α) : ℝ)) < r' * ((k : ℝ) + 1)}
  have hM₁ := isPoissonRandomMeasure_fst_canonicalTwoClass lam₁ lam₂
  have hM₂ := isPoissonRandomMeasure_snd_canonicalTwoClass lam₁ lam₂
  have hind := indepFun_canonicalTwoClass lam₁ lam₂
  have hae_sub : Cross ≤ᵐ[P] ⋃ k ∈ Finset.range n, Ak k := by
    filter_upwards [ae_isSimpleDisjointConfig hM₁ hM₂ hind] with ω hcfg hω
    obtain ⟨k, hk, hlt⟩ := cross_imp_shifted_grid hcfg hβ₂ hα_pos n hω
    refine Set.mem_iUnion₂.mpr ⟨k, hk, ?_⟩
    change (n : ℝ) - ((arrivalCount ω.1 (((n - k : ℕ) : ℝ≥0) / α) : ℝ) +
      (arrivalCount ω.2 (((n - k : ℕ) : ℝ≥0) / α) : ℝ)) < r' * ((k : ℝ) + 1)
    rwa [NNReal.coe_div] at hlt
  have hprob_union : P.real Cross ≤ ∑ k ∈ Finset.range n, P.real (Ak k) :=
    (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hae_sub)).trans
      (measureReal_biUnion_finset_le P (Finset.range n) Ak)
  have hterm : ∀ k ∈ Finset.range n, P.real (Ak k) ≤
      Real.exp (-(δ * (n : ℝ) - r') ^ 2 / (2 * (n : ℝ))) := by
    intro k hk
    have hk_lt : k < n := Finset.mem_range.mp hk
    let u_k : ℝ≥0 := ((n - k : ℕ) : ℝ≥0) / α
    let μ_k : ℝ≥0 := r * u_k
    have hlaw := hasLaw_total_arrivalCount lam₁ lam₂ u_k
    have hμk_eq : (μ_k : ℝ) = r' * ((n : ℝ) - (k : ℝ)) := by
      simp only [μ_k, u_k, r', NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
        Nat.cast_sub hk_lt.le]
      ring
    let S_k : Set ℕ := {m : ℕ | (μ_k : ℝ) + (δ * (n : ℝ) - r') ≤ (m : ℝ)}
    have hsub_k : Ak k ⊆ (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦
        arrivalCount ω.1 u_k + arrivalCount ω.2 u_k) ⁻¹' S_k := by
      intro ω hω
      change (n : ℝ) - ((arrivalCount ω.1 u_k : ℝ) + (arrivalCount ω.2 u_k : ℝ)) <
        r' * ((k : ℝ) + 1) at hω
      simp only [Set.mem_preimage, S_k, Set.mem_ofPred_eq, Nat.cast_add, hμk_eq]
      dsimp [δ]
      linarith
    have hpre_prob : P.real ((fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦
        arrivalCount ω.1 u_k + arrivalCount ω.2 u_k) ⁻¹' S_k) = (poissonMeasure μ_k).real S_k :=
      hlaw.measureReal_eq MeasurableSet.of_discrete
    have hsum_μx : (μ_k : ℝ) + (δ * (n : ℝ) - r') = (n : ℝ) - r' * ((k : ℝ) + 1) := by
      rw [hμk_eq]; dsimp [δ]; ring
    have hμx_pos : 0 < (μ_k : ℝ) + (δ * (n : ℝ) - r') :=
      add_pos_of_nonneg_of_pos μ_k.coe_nonneg hx_pos
    have hμx_le_n : (μ_k : ℝ) + (δ * (n : ℝ) - r') ≤ (n : ℝ) := by
      rw [hsum_μx]
      linarith [mul_nonneg hr'_nn (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
    have hexp_mono : -((δ * (n : ℝ) - r') ^ 2) / (2 * ((μ_k : ℝ) + (δ * (n : ℝ) - r'))) ≤
        -((δ * (n : ℝ) - r') ^ 2) / (2 * (n : ℝ)) := by
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    exact (measureReal_mono hsub_k (measure_ne_top P _)).trans
      (hpre_prob.le.trans ((poissonMeasure_real_Ici_le_exp μ_k hx_pos).trans
        (Real.exp_le_exp.mpr hexp_mono)))
  refine hprob_union.trans ?_
  calc
    ∑ k ∈ Finset.range n, P.real (Ak k)
      ≤ ∑ _k ∈ Finset.range n, Real.exp (-(δ * (n : ℝ) - r') ^ 2 / (2 * (n : ℝ))) :=
          Finset.sum_le_sum hterm
    _ = (n : ℝ) * Real.exp (-(δ * (n : ℝ) - r') ^ 2 / (2 * (n : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- When `α > lam₁ + lam₂` and `β ≤ lam₁ + lam₂`, the probability that the `β`-induced sample path
crosses strictly below `β * t` on `[0, n / α]` converges to `0` as `n → ∞`. -/
theorem tendsto_prob_cross_high_alpha {lam₁ lam₂ β α : ℝ≥0}
    (hβ₂ : (β : ℝ) ≤ ((lam₁ + lam₂ : ℝ≥0) : ℝ))
    (hα : ((lam₁ + lam₂ : ℝ≥0) : ℝ) < (α : ℝ)) :
    Tendsto (fun n : ℕ ↦ (canonicalTwoClassMeasure lam₁ lam₂).real
      {ω | ∃ t ∈ Set.Icc (0 : ℝ≥0) ((n : ℝ≥0) / α),
        (samplePath (β : ℝ) n ω.1 ω.2 ((n : ℝ≥0) / α) t : ℝ) < (β : ℝ) * (t : ℝ)})
      atTop (𝓝 0) := by
  let r' : ℝ := ((lam₁ + lam₂ : ℝ≥0) : ℝ) / (α : ℝ)
  let δ : ℝ := 1 - r'
  have hα_posR : (0 : ℝ) < (α : ℝ) := lt_of_le_of_lt (lam₁ + lam₂).coe_nonneg hα
  have hr'_nn : 0 ≤ r' := div_nonneg (lam₁ + lam₂).coe_nonneg hα_posR.le
  have hδ_pos : 0 < δ := sub_pos.mpr ((div_lt_one hα_posR).mpr hα)
  let c : ℝ := δ ^ 2 / 8
  have hc_pos : 0 < c := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((2 * r' + 1) / δ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_nat_mul_exp_neg_mul hc_pos) (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (le_of_max_le_right hn)
  have hn_gt : (2 * r' + 1) / δ < (n : ℝ) :=
    lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_of_max_le_left hn))
  have hδn : 2 * r' + 1 < δ * (n : ℝ) := by
    rw [div_lt_iff₀ hδ_pos] at hn_gt
    linarith
  have hhalf : δ * (n : ℝ) / 2 ≤ δ * (n : ℝ) - r' := by linarith
  have hprob := prob_cross_high_alpha_le hβ₂ hα (n := n) (by linarith)
  have hsq : (δ * (n : ℝ) / 2) ^ 2 ≤ (δ * (n : ℝ) - r') ^ 2 :=
    pow_le_pow_left₀ (by positivity) hhalf 2
  have hexp_le : -((δ * (n : ℝ) - r') ^ 2) / (2 * (n : ℝ)) ≤ -c * (n : ℝ) := by
    have h1 : -c * (n : ℝ) = -((δ * (n : ℝ) / 2) ^ 2) / (2 * (n : ℝ)) := by
      dsimp [c]
      field_simp [hn_pos.ne']
      ring
    rw [h1, neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right hsq (by positivity)
  exact hprob.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (Nat.cast_nonneg n))

/-- High-inventory zero-regret limit: for `0 ≤ p₂ ≤ p₁`, `0 < lam₁`, `0 < lam₂`,
`β ∈ (lam₁, lam₁ + lam₂)`, and `α > lam₁ + lam₂`, expected regret
`regret p₁ p₂ lam₁ lam₂ β n (n / α)` converges to `0` as `n → ∞`. -/
theorem tendsto_regret_high_alpha {p₁ p₂ : ℝ} (hp₂ : 0 ≤ p₂) (hp : p₂ ≤ p₁)
    {lam₁ lam₂ β α : ℝ≥0} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hβ₁ : (lam₁ : ℝ) < (β : ℝ)) (hβ₂ : (β : ℝ) < ((lam₁ + lam₂ : ℝ≥0) : ℝ))
    (hα : ((lam₁ + lam₂ : ℝ≥0) : ℝ) < (α : ℝ)) :
    Tendsto (fun n : ℕ ↦ regret p₁ p₂ lam₁ lam₂ (β : ℝ) n ((n : ℝ≥0) / α)) atTop (𝓝 0) := by
  have hβ_posR : (0 : ℝ) < (β : ℝ) := lt_trans (NNReal.coe_pos.mpr hlam₁) hβ₁
  have hα_posR : (0 : ℝ) < (α : ℝ) := lt_trans hβ_posR (lt_trans hβ₂ hα)
  obtain ⟨η_hat, _, _, hfloor_t, _, _⟩ := exists_bound_floor hlam₁ hlam₂ hβ₁ hβ₂
  have htend_cross := tendsto_prob_cross_high_alpha hβ₂.le hα
  have htend_upper : Tendsto (fun n : ℕ ↦ p₁ * η_hat *
      (canonicalTwoClassMeasure lam₁ lam₂).real
        {ω | ∃ t ∈ Set.Icc (0 : ℝ≥0) ((n : ℝ≥0) / α),
          (samplePath (β : ℝ) n ω.1 ω.2 ((n : ℝ≥0) / α) t : ℝ) < (β : ℝ) * (t : ℝ)})
      atTop (𝓝 0) := by
    simpa [mul_zero] using htend_cross.const_mul (p₁ * η_hat)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_upper
    (Filter.Eventually.of_forall fun n ↦ regret_nonneg hp₂ hp lam₁ lam₂ (β : ℝ) n ((n : ℝ≥0) / α))
    ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine regret_above_le_mul_prob_cross hp₂ hp hβ_posR (fun s _ ↦ hfloor_t s) ?_
  rw [NNReal.coe_div, NNReal.coe_natCast, ← mul_div_assoc, div_lt_iff₀ hα_posR,
    mul_comm (n : ℝ) (α : ℝ)]
  exact mul_lt_mul_of_pos_right (lt_trans hβ₂ hα) (Nat.cast_pos.mpr hn)

private theorem hit_imp_grid_offline_le {μ₁ μ₂ : Measure ℝ≥0} {β : ℝ≥0} (hβ : 0 < β)
    (n : ℕ) (T : ℝ≥0)
    (hhit : ∃ t ∈ Set.Ioc (0 : ℝ≥0) T, (samplePath (β : ℝ) n μ₁ μ₂ T t : ℝ) = (β : ℝ) * (t : ℝ)) :
    ∃ m ∈ Finset.Icc 1 n, arrivalCount μ₁ (T - (m : ℝ≥0) / β) ≤ n - m := by
  have hβR : (0 : ℝ) < (β : ℝ) := NNReal.coe_pos.mpr hβ
  obtain ⟨t, ⟨ht0, _⟩, heq⟩ := hhit
  set z : ℤ := samplePath (β : ℝ) n μ₁ μ₂ T t
  have hz_posR : (0 : ℝ) < (z : ℝ) := by
    rw [heq]
    exact mul_pos hβR (NNReal.coe_pos.mpr ht0)
  have hz_pos : 1 ≤ z := by
    have : (0 : ℤ) < z := Int.cast_pos.mp hz_posR
    omega
  have hz_le_sub : z ≤ (n : ℤ) - (arrivalCount μ₁ (T - t) : ℤ) :=
    samplePath_le_sub_offline (β : ℝ) n μ₁ μ₂ T t
  have hz_le_n : z ≤ (n : ℤ) := by omega
  let m : ℕ := z.toNat
  have hm_cast : (m : ℤ) = z := Int.toNat_of_nonneg (by omega)
  have hm_Icc : m ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have ht_eq : t = (m : ℝ≥0) / β := by
    apply NNReal.eq
    rw [NNReal.coe_div, NNReal.coe_natCast, eq_div_iff hβR.ne', mul_comm]
    have hmR : (m : ℝ) = (z : ℝ) := by exact_mod_cast hm_cast
    linarith
  rw [← hm_cast, ht_eq] at hz_le_sub
  exact ⟨m, hm_Icc, by omega⟩

/-- Quantitative exponential upper bound on the `β`-line hitting probability when
`0 < α < lam₁ < β`: for every `n ≥ 1`, the probability that the sample path hits `β * t` on
`(0, n / α]` is at most `n * exp (-((lam₁ / α - 1) ^ 2 / (2 * (lam₁ / α))) * n)`. -/
theorem prob_hit_low_alpha_le {lam₁ lam₂ β α : ℝ≥0}
    (hα₀ : 0 < α) (hα : (α : ℝ) < (lam₁ : ℝ)) (hβ₁ : (lam₁ : ℝ) < (β : ℝ))
    {n : ℕ} (hn : 1 ≤ n) :
    (canonicalTwoClassMeasure lam₁ lam₂).real
        {ω | ∃ t ∈ Set.Ioc (0 : ℝ≥0) ((n : ℝ≥0) / α),
          (samplePath (β : ℝ) n ω.1 ω.2 ((n : ℝ≥0) / α) t : ℝ) = (β : ℝ) * (t : ℝ)} ≤
      (n : ℝ) * Real.exp
        (-(((lam₁ : ℝ) / (α : ℝ) - 1) ^ 2 / (2 * ((lam₁ : ℝ) / (α : ℝ)))) * (n : ℝ)) := by
  let P := canonicalTwoClassMeasure lam₁ lam₂
  have hα_posR : (0 : ℝ) < (α : ℝ) := NNReal.coe_pos.mpr hα₀
  have hlam₁_posR : (0 : ℝ) < (lam₁ : ℝ) := lt_trans hα_posR hα
  have hβ_posR : (0 : ℝ) < (β : ℝ) := lt_trans hlam₁_posR hβ₁
  have hβ_pos : 0 < β := NNReal.coe_pos.mp hβ_posR
  have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let T_n : ℝ≥0 := (n : ℝ≥0) / α
  let γ : ℝ := (lam₁ : ℝ) / (α : ℝ) - 1
  have hγ_pos : 0 < γ := sub_pos.mpr ((one_lt_div hα_posR).mpr hα)
  have hx_pos : 0 < γ * (n : ℝ) := mul_pos hγ_pos hn_posR
  let Hit : Set (Measure ℝ≥0 × Measure ℝ≥0) :=
    {ω | ∃ t ∈ Set.Ioc (0 : ℝ≥0) T_n,
      (samplePath (β : ℝ) n ω.1 ω.2 T_n t : ℝ) = (β : ℝ) * (t : ℝ)}
  let Bm : ℕ → Set (Measure ℝ≥0 × Measure ℝ≥0) := fun m ↦
    {ω | arrivalCount ω.1 (T_n - (m : ℝ≥0) / β) ≤ n - m}
  have hsub : Hit ⊆ ⋃ m ∈ Finset.Icc 1 n, Bm m := fun ω hω ↦ by
    obtain ⟨m, hm, hle⟩ := hit_imp_grid_offline_le hβ_pos n T_n hω
    exact Set.mem_iUnion₂.mpr ⟨m, hm, hle⟩
  have hprob_union : P.real Hit ≤ ∑ m ∈ Finset.Icc 1 n, P.real (Bm m) :=
    (measureReal_mono hsub (measure_ne_top P _)).trans
      (measureReal_biUnion_finset_le P (Finset.Icc 1 n) Bm)
  have hM₁ := isPoissonRandomMeasure_fst_canonicalTwoClass lam₁ lam₂
  have hterm : ∀ m ∈ Finset.Icc 1 n, P.real (Bm m) ≤
      Real.exp (-(γ ^ 2 / (2 * ((lam₁ : ℝ) / (α : ℝ)))) * (n : ℝ)) := by
    intro m hm
    obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hm
    have hm_le_T : (m : ℝ≥0) / β ≤ T_n := by
      rw [← NNReal.coe_le_coe, NNReal.coe_div, NNReal.coe_div, NNReal.coe_natCast,
        NNReal.coe_natCast]
      have h1 : (m : ℝ) / (β : ℝ) ≤ (n : ℝ) / (β : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hmn) hβ_posR.le
      have h2 : (n : ℝ) / (β : ℝ) ≤ (n : ℝ) / (α : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg n) hα_posR (lt_trans hα hβ₁).le
      exact h1.trans h2
    let u_m : ℝ≥0 := T_n - (m : ℝ≥0) / β
    let μ_m : ℝ≥0 := lam₁ * u_m
    have hμm_eq : (μ_m : ℝ) = ((lam₁ : ℝ) / (α : ℝ)) * (n : ℝ) -
        ((lam₁ : ℝ) / (β : ℝ)) * (m : ℝ) := by
      simp only [μ_m, u_m, T_n, NNReal.coe_mul, NNReal.coe_sub hm_le_T, NNReal.coe_div,
        NNReal.coe_natCast]
      ring
    have hgap : ((n - m : ℕ) : ℝ) ≤ (μ_m : ℝ) - γ * (n : ℝ) := by
      rw [Nat.cast_sub hmn, hμm_eq]
      dsimp [γ]
      have hβ_frac : 0 ≤ (1 - (lam₁ : ℝ) / (β : ℝ)) * (m : ℝ) :=
        mul_nonneg (sub_nonneg.mpr ((div_lt_one hβ_posR).mpr hβ₁).le) (Nat.cast_nonneg m)
      linarith
    have hx_le_μm : γ * (n : ℝ) ≤ (μ_m : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) (n - m)]
    have hμm_le : (μ_m : ℝ) ≤ ((lam₁ : ℝ) / (α : ℝ)) * (n : ℝ) := by
      rw [hμm_eq]
      linarith [mul_nonneg (div_nonneg hlam₁_posR.le hβ_posR.le) (Nat.cast_nonneg m)]
    let S_m : Set ℕ := {k : ℕ | (k : ℝ) ≤ (μ_m : ℝ) - γ * (n : ℝ)}
    have hBm_sub : Bm m ⊆ (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦ arrivalCount ω.1 u_m) ⁻¹' S_m := by
      intro ω hω
      simp only [Set.mem_preimage, S_m, Set.mem_ofPred_eq]
      exact (Nat.cast_le.mpr hω).trans hgap
    have hpre_prob : P.real ((fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦ arrivalCount ω.1 u_m) ⁻¹' S_m) =
        (poissonMeasure μ_m).real S_m :=
      (hasLaw_arrivalCount hM₁ u_m).measureReal_eq MeasurableSet.of_discrete
    have hμm_pos : 0 < (μ_m : ℝ) := lt_of_lt_of_le hx_pos hx_le_μm
    have hexp_mono : -((γ * (n : ℝ)) ^ 2) / (2 * (μ_m : ℝ)) ≤
        -(γ ^ 2 / (2 * ((lam₁ : ℝ) / (α : ℝ)))) * (n : ℝ) := by
      have h1 : -(γ ^ 2 / (2 * ((lam₁ : ℝ) / (α : ℝ)))) * (n : ℝ) =
          -((γ * (n : ℝ)) ^ 2) / (2 * (((lam₁ : ℝ) / (α : ℝ)) * (n : ℝ))) := by
        field_simp [hlam₁_posR.ne', hα_posR.ne', hn_posR.ne']
      rw [h1, neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    exact (measureReal_mono hBm_sub (measure_ne_top P _)).trans
      (hpre_prob.le.trans ((poissonMeasure_real_Iic_le_exp μ_m hx_pos hx_le_μm).trans
        (Real.exp_le_exp.mpr hexp_mono)))
  refine hprob_union.trans ?_
  calc
    ∑ m ∈ Finset.Icc 1 n, P.real (Bm m)
      ≤ ∑ _m ∈ Finset.Icc 1 n, Real.exp (-(γ ^ 2 / (2 * ((lam₁ : ℝ) / (α : ℝ)))) * (n : ℝ)) :=
          Finset.sum_le_sum hterm
    _ = (n : ℝ) * Real.exp (-(γ ^ 2 / (2 * ((lam₁ : ℝ) / (α : ℝ)))) * (n : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]

/-- When `0 < α < lam₁ < β`, the probability that the `β`-induced sample path hits `β * t` on
`(0, n / α]` converges to `0` as `n → ∞`. -/
theorem tendsto_prob_hit_low_alpha {lam₁ lam₂ β α : ℝ≥0}
    (hα₀ : 0 < α) (hα : (α : ℝ) < (lam₁ : ℝ)) (hβ₁ : (lam₁ : ℝ) < (β : ℝ)) :
    Tendsto (fun n : ℕ ↦ (canonicalTwoClassMeasure lam₁ lam₂).real
      {ω | ∃ t ∈ Set.Ioc (0 : ℝ≥0) ((n : ℝ≥0) / α),
        (samplePath (β : ℝ) n ω.1 ω.2 ((n : ℝ≥0) / α) t : ℝ) = (β : ℝ) * (t : ℝ)})
      atTop (𝓝 0) := by
  have hα_posR : (0 : ℝ) < (α : ℝ) := NNReal.coe_pos.mpr hα₀
  have hlam₁_posR : (0 : ℝ) < (lam₁ : ℝ) := lt_trans hα_posR hα
  let γ : ℝ := (lam₁ : ℝ) / (α : ℝ) - 1
  have hγ_pos : 0 < γ := sub_pos.mpr ((one_lt_div hα_posR).mpr hα)
  let c : ℝ := γ ^ 2 / (2 * ((lam₁ : ℝ) / (α : ℝ)))
  have hc_pos : 0 < c := by positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_nat_mul_exp_neg_mul hc_pos) (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact prob_hit_low_alpha_le hα₀ hα hβ₁ hn

/-- Low-inventory zero-regret limit: for `0 ≤ p₂ ≤ p₁`, `0 < lam₁`, `0 < lam₂`,
`β ∈ (lam₁, lam₁ + lam₂)`, and `0 < α < lam₁`, expected regret `regret p₁ p₂ lam₁ lam₂ β n (n / α)`
converges to `0` as `n → ∞`. -/
theorem tendsto_regret_low_alpha {p₁ p₂ : ℝ} (hp₂ : 0 ≤ p₂) (hp : p₂ ≤ p₁)
    {lam₁ lam₂ β α : ℝ≥0} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hβ₁ : (lam₁ : ℝ) < (β : ℝ)) (hβ₂ : (β : ℝ) < ((lam₁ + lam₂ : ℝ≥0) : ℝ))
    (hα₀ : 0 < α) (hα : (α : ℝ) < (lam₁ : ℝ)) :
    Tendsto (fun n : ℕ ↦ regret p₁ p₂ lam₁ lam₂ (β : ℝ) n ((n : ℝ≥0) / α)) atTop (𝓝 0) := by
  have hα_posR : (0 : ℝ) < (α : ℝ) := NNReal.coe_pos.mpr hα₀
  have hβ_posR : (0 : ℝ) < (β : ℝ) := lt_trans (NNReal.coe_pos.mpr hlam₁) hβ₁
  obtain ⟨η₀, _, hon, _⟩ := exists_bound_on_line hp₂ hp hlam₁ hlam₂ hβ₁ hβ₂
  have htend_hit := tendsto_prob_hit_low_alpha (lam₂ := lam₂) hα₀ hα hβ₁
  have htend_upper : Tendsto (fun n : ℕ ↦ p₁ * η₀ *
      (canonicalTwoClassMeasure lam₁ lam₂).real
        {ω | ∃ t ∈ Set.Ioc (0 : ℝ≥0) ((n : ℝ≥0) / α),
          (samplePath (β : ℝ) n ω.1 ω.2 ((n : ℝ≥0) / α) t : ℝ) = (β : ℝ) * (t : ℝ)})
      atTop (𝓝 0) := by
    simpa [mul_zero] using htend_hit.const_mul (p₁ * η₀)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_upper
    (Filter.Eventually.of_forall fun n ↦ regret_nonneg hp₂ hp lam₁ lam₂ (β : ℝ) n ((n : ℝ≥0) / α))
    ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine regret_below_le_mul_prob_hit hp₂ hp hβ_posR
    (fun m ↦ by simpa only [Real.toNNReal_coe] using hon m) ?_
  rw [NNReal.coe_div, NNReal.coe_natCast, ← mul_div_assoc, lt_div_iff₀ hα_posR,
    mul_comm (n : ℝ) (α : ℝ)]
  exact mul_lt_mul_of_pos_right (lt_trans hα hβ₁) (Nat.cast_pos.mpr hn)

/-! ### 5. Unknown-Rate Robustness and Online Acceptance Proportions (Section 2.5) -/

/-- Exact interval characterization of robust threshold slopes: when arrival rates lie in
`[L₁, U₁] × [L₂, U₂]` (`L₁ ≤ U₁`, `L₂ ≤ U₂`), a threshold slope `β` satisfies
`lam₁ < β < lam₁ + lam₂` for every `(lam₁, lam₂)` in the support rectangle if and only if
`U₁ < β` and `β < L₁ + L₂`. -/
theorem forall_mem_Icc_lt_beta_iff {L₁ U₁ L₂ U₂ β : ℝ≥0}
    (h1 : L₁ ≤ U₁) (h2 : L₂ ≤ U₂) :
    (∀ lam₁ ∈ Set.Icc L₁ U₁, ∀ lam₂ ∈ Set.Icc L₂ U₂,
      (lam₁ : ℝ) < (β : ℝ) ∧ (β : ℝ) < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) ↔
      (U₁ : ℝ) < (β : ℝ) ∧ (β : ℝ) < (L₁ : ℝ) + (L₂ : ℝ) := by
  constructor
  · intro hall
    have hUL := (hall U₁ ⟨h1, le_rfl⟩ L₂ ⟨le_rfl, h2⟩).1
    have hLL := (hall L₁ ⟨le_rfl, h1⟩ L₂ ⟨le_rfl, h2⟩).2
    rw [NNReal.coe_add] at hLL
    exact ⟨hUL, hLL⟩
  · rintro ⟨hU, hL⟩ lam₁ ⟨hL₁, hU₁⟩ lam₂ ⟨hL₂, _⟩
    rw [NNReal.coe_add]
    exact ⟨lt_of_le_of_lt (NNReal.coe_le_coe.mpr hU₁) hU,
      lt_of_lt_of_le hL (add_le_add (NNReal.coe_le_coe.mpr hL₁) (NNReal.coe_le_coe.mpr hL₂))⟩

/-- Robust constant-regret and asymptotic-optimality guarantee under unknown arrival rates: if
`0 < L₁ ≤ U₁`, `0 < L₂ ≤ U₂`, and `β ∈ (U₁, L₁ + L₂)`, then without knowing `(lam₁, lam₂)` beyond
`lam₁ ∈ [L₁, U₁]` and `lam₂ ∈ [L₂, U₂]`, the `β`-LT policy achieves uniformly bounded positive
regret and asymptotic optimality `regret / n → 0`. -/
theorem exists_uniform_regret_bound_of_mem_Icc {p₁ p₂ : ℝ} (hp₂ : 0 < p₂) (hp : p₂ < p₁)
    {L₁ U₁ L₂ U₂ lam₁ lam₂ β : ℝ≥0} (hL₁ : 0 < L₁) (h1 : L₁ ≤ U₁)
    (hL₂ : 0 < L₂) (h2 : L₂ ≤ U₂)
    (hβ₁ : (U₁ : ℝ) < (β : ℝ)) (hβ₂ : (β : ℝ) < (L₁ : ℝ) + (L₂ : ℝ))
    (hlam₁ : lam₁ ∈ Set.Icc L₁ U₁) (hlam₂ : lam₂ ∈ Set.Icc L₂ U₂) :
    (∃ ρ_hat : ℝ, 0 < ρ_hat ∧
      ∀ (n : ℕ) (α : ℝ≥0), 0 < α → regret p₁ p₂ lam₁ lam₂ (β : ℝ) n ((n : ℝ≥0) / α) ≤ ρ_hat) ∧
    (∀ α : ℝ≥0, Tendsto (fun n : ℕ ↦ regret p₁ p₂ lam₁ lam₂ (β : ℝ) n ((n : ℝ≥0) / α) / (n : ℝ))
      atTop (𝓝 0)) := by
  obtain ⟨hβ_lo, hβ_hi⟩ := (forall_mem_Icc_lt_beta_iff h1 h2).mpr ⟨hβ₁, hβ₂⟩ lam₁ hlam₁ lam₂ hlam₂
  have hpos₁ : 0 < lam₁ := lt_of_lt_of_le hL₁ hlam₁.1
  have hpos₂ : 0 < lam₂ := lt_of_lt_of_le hL₂ hlam₂.1
  exact ⟨exists_uniform_regret_bound hp₂ hp hpos₁ hpos₂ hβ_lo hβ_hi,
    fun α ↦ tendsto_div_regret_zero hp₂.le hp.le hpos₁ hpos₂ hβ_lo hβ_hi⟩

/-- Concrete unknown-rate support instance: when `lam₁ ∈ [18, 22]` and `lam₂ ∈ [15, 20]`, the
viable threshold slopes valid across all `(lam₁, lam₂)` in the support rectangle are precisely
`β ∈ (22, 33)`, and every such `β`-LT policy achieves uniformly bounded regret and asymptotic
optimality. -/
theorem robust_beta_example_22_33 {p₁ p₂ : ℝ} (hp₂ : 0 < p₂) (hp : p₂ < p₁) (β : ℝ≥0) :
    ((∀ lam₁ ∈ Set.Icc (18 : ℝ≥0) 22, ∀ lam₂ ∈ Set.Icc (15 : ℝ≥0) 20,
        (lam₁ : ℝ) < (β : ℝ) ∧ (β : ℝ) < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) ↔
      (22 : ℝ) < (β : ℝ) ∧ (β : ℝ) < 33) ∧
    ((22 : ℝ) < (β : ℝ) → (β : ℝ) < 33 →
      ∀ lam₁ ∈ Set.Icc (18 : ℝ≥0) 22, ∀ lam₂ ∈ Set.Icc (15 : ℝ≥0) 20,
        (∃ ρ_hat : ℝ, 0 < ρ_hat ∧ ∀ (n : ℕ) (α : ℝ≥0), 0 < α →
          regret p₁ p₂ lam₁ lam₂ (β : ℝ) n ((n : ℝ≥0) / α) ≤ ρ_hat) ∧
        (∀ α : ℝ≥0,
          Tendsto (fun n : ℕ ↦ regret p₁ p₂ lam₁ lam₂ (β : ℝ) n ((n : ℝ≥0) / α) / (n : ℝ))
            atTop (𝓝 0))) := by
  have h1 : (18 : ℝ≥0) ≤ 22 := by norm_num
  have h2 : (15 : ℝ≥0) ≤ 20 := by norm_num
  have hiff := forall_mem_Icc_lt_beta_iff (β := β) h1 h2
  have hsum : ((18 : ℝ≥0) : ℝ) + ((15 : ℝ≥0) : ℝ) = 33 := by norm_num
  rw [hsum] at hiff
  refine ⟨hiff, fun hβ₁ hβ₂ lam₁ hlam₁ lam₂ hlam₂ ↦ ?_⟩
  exact exists_uniform_regret_bound_of_mem_Icc hp₂ hp (by norm_num) h1 (by norm_num) h2
    hβ₁ (by rw [hsum]; exact hβ₂) hlam₁ hlam₂

end Papers.arxiv_2403_11443
