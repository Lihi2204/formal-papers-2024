module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ege C. Kaya, Michael Hibbard, Takashi
   Tanaka, Ufuk Topcu, Abolfazl Hashemi, "Randomized Greedy Methods for Weak Submodular Sensor
   Selection with Robustness Considerations", arXiv:2404.03740 (arXiv:2404.03740v2),
   https://arxiv.org/abs/2404.03740, DOI: https://doi.org/10.1016/j.automatica.2024.111984.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Martingale.Basic

import PaperLib.Probability.Martingale.QueueDrift
import TauCeti.Analysis.SpecialFunctions.Exp.Chord
import TauCeti.Probability.Moments.Azuma

/-!
# Stopped Cost-Weighted Step-Efficiency Concentration

This module proves stopped exponential supermartingale moment generating function bounds and
high-probability lower-tail concentration inequalities for simultaneously adapted cost-efficiency
pairs `(C_t, η_t) ∈ [0, c_max] × [0, 1]` on general probability spaces.

## Main declarations

* `Papers.arxiv_2404_03740.sum_range_stopped_eq_sum_range_indicator`,
  `Papers.arxiv_2404_03740.integral_exp_sum_range_le_one_of_condExp_le_one`,
  `Papers.arxiv_2404_03740.measureReal_lt_sub_sqrt_le_of_mgf`
* `Papers.arxiv_2404_03740.integral_exp_stopped_cost_eff_le_one_of_indicator`,
  `Papers.arxiv_2404_03740.measureReal_stopped_cost_eff_lt_le_of_indicator`,
  `Papers.arxiv_2404_03740.integral_exp_stopped_cost_eff_le_one`,
  `Papers.arxiv_2404_03740.measureReal_stopped_cost_eff_lt_le`,
  `Papers.arxiv_2404_03740.measureReal_stopped_cost_eff_lt_le_of_mem_Icc`

## Source correspondence

Provides the stopped cost-weighted step-efficiency concentration engine underlying the repaired
high-probability guarantees for `\label{thm:mrg-mar}` (`main.tex:365`) and `\label{thm:dual}`
(`main.tex:562`) in `main.tex` (`arXiv:2404.03740v2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_03740

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

/-! ### Stopped cost-weighted step-efficiency concentration engine -/

section StoppedConcentration

/-- Rewrites a stopped finite sum `∑_{t < τ ω} g t ω` bounded by `τ ω ≤ N` as a fixed-horizon sum
of `{ω' | t < τ ω'}` indicators. -/
theorem sum_range_stopped_eq_sum_range_indicator {Ω : Type*} {N : ℕ} {τ : Ω → ℕ}
    (hτN : ∀ ω, τ ω ≤ N) (g : ℕ → Ω → ℝ) (ω : Ω) :
    ∑ t ∈ Finset.range (τ ω), g t ω =
      ∑ t ∈ Finset.range N, ({ω' : Ω | t < τ ω'}.indicator (g t)) ω := by
  rw [← Finset.sum_subset (Finset.range_mono (hτN ω))]
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    exact (Set.indicator_of_mem (show ω ∈ {ω' : Ω | t < τ ω'} from Finset.mem_range.mp ht)
      (g t)).symm
  · intro t _ ht_not
    exact Set.indicator_of_notMem
      (show ω ∉ {ω' : Ω | t < τ ω'} by simpa [Finset.mem_range] using ht_not) (g t)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- Inductive exponential supermartingale moment generating function bound: if each adapted step
satisfies `P[exp (step t) | ℱ t] ≤ 1` a.e., then `∫ exp (∑_{t < N} step t) ∂P ≤ 1`. -/
theorem integral_exp_sum_range_le_one_of_condExp_le_one [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N : ℕ} {step : ℕ → Ω → ℝ} {B : ℕ → ℝ}
    (hstep_meas : ∀ t < N, StronglyMeasurable[ℱ (t + 1)] (step t))
    (hstep_bdd : ∀ t < N, ∀ᵐ ω ∂P, step t ω ≤ B t)
    (hstep_ce : ∀ t < N, P[fun ω ↦ Real.exp (step t ω) | ℱ t] ≤ᵐ[P] fun _ ↦ (1 : ℝ)) :
    Integrable (fun ω ↦ Real.exp (∑ t ∈ Finset.range N, step t ω)) P ∧
      ∫ ω, Real.exp (∑ t ∈ Finset.range N, step t ω) ∂P ≤ 1 := by
  let M : ℕ → Ω → ℝ := fun k ω ↦ ∑ t ∈ Finset.range k, step t ω
  suffices hM : ∀ k ≤ N,
      StronglyMeasurable[ℱ k] (M k) ∧
      Integrable (fun ω ↦ Real.exp (M k ω)) P ∧
      ∫ ω, Real.exp (M k ω) ∂P ≤ 1 by
    obtain ⟨_, hint, hle⟩ := hM N le_rfl
    exact ⟨hint, hle⟩
  intro k hk
  induction k with
  | zero =>
    have hM0 : M 0 = 0 := by ext ω; simp [M]
    rw [hM0]
    refine ⟨stronglyMeasurable_zero, ?_, ?_⟩
    · simp only [Pi.zero_apply, Real.exp_zero]; exact integrable_const 1
    · simp only [Pi.zero_apply, Real.exp_zero, integral_const, smul_eq_mul, Measure.real,
        measure_univ, ENNReal.toReal_one, mul_one, le_refl]
  | succ k ih =>
    have hk_lt : k < N := Nat.lt_of_succ_le hk
    obtain ⟨hMk_meas, hMk_int, hMk_le⟩ := ih (Nat.le_of_succ_le hk)
    have hMsucc_eq : M (k + 1) = M k + step k := by ext ω; simp [M, Finset.sum_range_succ]
    have hMsucc_meas : StronglyMeasurable[ℱ (k + 1)] (M (k + 1)) := by
      rw [hMsucc_eq]
      exact (hMk_meas.mono (ℱ.mono (Nat.le_succ k))).add (hstep_meas k hk_lt)
    have hexp_step_bdd : ∀ᵐ ω ∂P, ‖Real.exp (step k ω)‖ ≤ Real.exp (B k) :=
      (hstep_bdd k hk_lt).mono fun _ hω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]; exact hω
    have hexp_step_int : Integrable (fun ω ↦ Real.exp (step k ω)) P :=
      Integrable.of_bound
        (Real.continuous_exp.comp_stronglyMeasurable
          ((hstep_meas k hk_lt).mono (ℱ.le (k + 1)))).aestronglyMeasurable
        _ hexp_step_bdd
    have hexp_prod_eq : (fun ω ↦ Real.exp (M (k + 1) ω)) =
        (fun ω ↦ Real.exp (M k ω)) * (fun ω ↦ Real.exp (step k ω)) := by
      ext ω; simp only [hMsucc_eq, Pi.add_apply, Pi.mul_apply, Real.exp_add]
    have hexp_prod_int :
        Integrable ((fun ω ↦ Real.exp (M k ω)) * (fun ω ↦ Real.exp (step k ω))) P :=
      hMk_int.mul_bdd hexp_step_int.aestronglyMeasurable hexp_step_bdd
    refine ⟨hMsucc_meas, hexp_prod_eq ▸ hexp_prod_int, ?_⟩
    rw [hexp_prod_eq, ← integral_condExp (ℱ.le k)]
    have hpull_le : P[(fun ω ↦ Real.exp (M k ω)) * (fun ω ↦ Real.exp (step k ω)) | ℱ k] ≤ᵐ[P]
        fun ω ↦ Real.exp (M k ω) := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left
        (Real.continuous_exp.comp_stronglyMeasurable hMk_meas) hexp_prod_int hexp_step_int,
        hstep_ce k hk_lt] with ω hp hs
      rw [hp, Pi.mul_apply]
      simpa using mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le
    exact (integral_mono_ae integrable_condExp hMk_int hpull_le).trans hMk_le

/-- Converts a quadratic-variance sub-Gaussian moment generating function bound into a
high-probability lower-tail bound at confidence level `δ ∈ (0, 1)`. -/
theorem measureReal_lt_sub_sqrt_le_of_mgf [IsProbabilityMeasure P]
    {S_eff S_cost V_path : Ω → ℝ} {μ V_cap δ : ℝ}
    (hV_nonneg : 0 ≤ V_cap) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (h_zero : ∀ᵐ ω ∂P, V_path ω ≤ 0 → S_eff ω = 0 ∧ S_cost ω = 0)
    (hV : ∀ᵐ ω ∂P, V_path ω ≤ V_cap)
    (hmgf : ∀ r : ℝ, 0 ≤ r →
      Integrable (fun ω ↦ Real.exp (r * (μ * S_cost ω - S_eff ω) - r ^ 2 / 8 * V_path ω)) P ∧
      ∫ ω, Real.exp (r * (μ * S_cost ω - S_eff ω) - r ^ 2 / 8 * V_path ω) ∂P ≤ 1) :
    P.real {ω | S_eff ω < μ * S_cost ω -
        Real.sqrt (1 / 2 * Real.log (1 / δ) * V_cap)} ≤ δ := by
  rcases hV_nonneg.eq_or_lt with rfl | hV_pos
  · let E₀ : Set Ω := {ω | S_eff ω < μ * S_cost ω -
      Real.sqrt (1 / 2 * Real.log (1 / δ) * 0)}
    have hae_not : ∀ᵐ ω ∂P, ω ∉ E₀ := by
      filter_upwards [hV, h_zero] with ω hVω h0ω
      obtain ⟨h1, h2⟩ := h0ω hVω
      simp [E₀, h1, h2]
    have hnull : P E₀ = 0 :=
      measure_mono_null (fun ω hω ↦ Classical.not_not.mpr hω) (ae_iff.mp hae_not)
    change P.real E₀ ≤ δ
    rw [Measure.real, hnull, ENNReal.toReal_zero]
    exact hδ0.le
  · have hL_pos : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ0 hδ1)
    set L : ℝ := Real.log (1 / δ)
    set ε : ℝ := Real.sqrt (1 / 2 * L * V_cap)
    have hε_pos : 0 < ε := Real.sqrt_pos.mpr (by positivity)
    set r : ℝ := 4 * ε / V_cap
    have hr : 0 ≤ r := div_nonneg (by positivity) hV_pos.le
    obtain ⟨hint, hbd⟩ := hmgf r hr
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P)
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hint (1 / δ)
    have hε_sq : ε ^ 2 = 1 / 2 * L * V_cap := Real.sq_sqrt (by positivity)
    have hopt : r * ε - r ^ 2 / 8 * V_cap = L := by
      rw [show r = 4 * ε / V_cap from rfl]
      field_simp [hV_pos.ne']
      linarith [hε_sq]
    let E : Set Ω := {ω | S_eff ω < μ * S_cost ω - ε}
    let G : Set Ω := {ω | V_path ω ≤ V_cap}
    have hGc_null : P Gᶜ = 0 := ae_iff.mp hV
    have hGc_real : P.real Gᶜ = 0 := by rw [Measure.real, hGc_null, ENNReal.toReal_zero]
    have hE_le : P.real E ≤ P.real (E ∩ G) := by
      have hcov : E ⊆ (E ∩ G) ∪ Gᶜ := fun ω hω ↦
        if hG : ω ∈ G then Or.inl ⟨hω, hG⟩ else Or.inr hG
      linarith [(measureReal_mono (μ := P) hcov).trans (measureReal_union_le (E ∩ G) Gᶜ)]
    have hsub : E ∩ G ⊆
        {ω | 1 / δ ≤ Real.exp (r * (μ * S_cost ω - S_eff ω) - r ^ 2 / 8 * V_path ω)} := by
      rintro ω ⟨hωE, hωG⟩
      simp only [E, G, Set.mem_ofPred_eq] at hωE hωG ⊢
      have hexp_ge : L ≤ r * (μ * S_cost ω - S_eff ω) - r ^ 2 / 8 * V_path ω := by
        rw [← hopt]
        linarith [mul_le_mul_of_nonneg_left (by linarith : ε ≤ μ * S_cost ω - S_eff ω) hr,
          mul_le_mul_of_nonneg_left hωG (show 0 ≤ r ^ 2 / 8 by positivity)]
      rw [← Real.exp_log (one_div_pos.mpr hδ0)]
      exact Real.exp_le_exp.mpr hexp_ge
    have hineq : (1 / δ) * P.real (E ∩ G) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (measureReal_mono (μ := P) hsub) (by positivity)).trans
        (hmarkov.trans hbd)
    have hmul := mul_le_mul_of_nonneg_left hineq hδ0.le
    rw [← mul_assoc, mul_one_div_cancel hδ0.ne', one_mul, mul_one] at hmul
    exact hE_le.trans hmul

private lemma stopped_cost_eff_mgf_aux [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N : ℕ} {τ : Ω → ℕ}
    (hτN : ∀ ω, τ ω ≤ N)
    (hτ_meas : ∀ t < N, MeasurableSet[ℱ t] {ω | t < τ ω})
    {C η : ℕ → Ω → ℝ} {c_max μ : ℝ}
    (hc_max : 0 ≤ c_max) (hμ : μ ∈ Set.Icc 0 1)
    (hC_meas : ∀ t < N, StronglyMeasurable[ℱ (t + 1)] (C t))
    (hη_meas : ∀ t < N, StronglyMeasurable[ℱ (t + 1)] (η t))
    (hC_bdd : ∀ t < N, ∀ᵐ ω ∂P, t < τ ω → C t ω ∈ Set.Icc 0 c_max)
    (hη_bdd : ∀ t < N, ∀ᵐ ω ∂P, t < τ ω → η t ω ∈ Set.Icc 0 1)
    (hdrift : ∀ t < N, ∀ᵐ ω ∂P, t < τ ω →
      0 ≤ P[{ω' | t < τ ω'}.indicator (fun ω' ↦ C t ω' * (η t ω' - μ)) | ℱ t] ω)
    {r : ℝ} (hr : 0 ≤ r) :
    let expArg : Ω → ℝ := fun ω ↦
      r * (∑ t ∈ Finset.range (τ ω), C t ω * (μ - η t ω)) -
        r ^ 2 * c_max ^ 2 / 8 * (τ ω : ℝ)
    Integrable (fun ω ↦ Real.exp (expArg ω)) P ∧
      ∫ ω, Real.exp (expArg ω) ∂P ≤ 1 := by
  let A : ℕ → Set Ω := fun t ↦ {ω | t < τ ω}
  let step : ℕ → Ω → ℝ := fun t ω ↦
    (A t).indicator (fun ω' ↦ r * (C t ω' * (μ - η t ω')) - r ^ 2 * c_max ^ 2 / 8) ω
  have hexpArg_eq : ∀ ω,
      r * (∑ t ∈ Finset.range (τ ω), C t ω * (μ - η t ω)) -
        r ^ 2 * c_max ^ 2 / 8 * (τ ω : ℝ) = ∑ t ∈ Finset.range N, step t ω := fun ω ↦ by
    have hcast : (τ ω : ℝ) = ∑ t ∈ Finset.range N, ({ω' : Ω | t < τ ω'}.indicator
        (fun _ ↦ (1 : ℝ))) ω := by
      simpa using sum_range_stopped_eq_sum_range_indicator hτN (fun _ _ ↦ (1 : ℝ)) ω
    rw [sum_range_stopped_eq_sum_range_indicator hτN (fun t ω' ↦ C t ω' * (μ - η t ω')) ω,
      hcast, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases ht : ω ∈ A t
    · dsimp only [A, step] at ht ⊢; simp [Set.indicator_of_mem ht]
    · dsimp only [A, step] at ht ⊢; simp [Set.indicator_of_notMem ht]
  have hstep_meas : ∀ t < N, StronglyMeasurable[ℱ (t + 1)] (step t) := fun t ht ↦
    ((((hC_meas t ht).mul (stronglyMeasurable_const.sub (hη_meas t ht))).const_mul r).sub
      stronglyMeasurable_const).indicator (ℱ.mono (Nat.le_succ t) _ (hτ_meas t ht))
  have hstep_bdd : ∀ t < N, ∀ᵐ ω ∂P, step t ω ≤ r * (μ * c_max) := fun t ht ↦ by
    filter_upwards [hC_bdd t ht, hη_bdd t ht] with ω hCω hηω
    by_cases hω : ω ∈ A t
    · obtain ⟨hC0, hC1⟩ := hCω hω
      obtain ⟨hη0, hη1⟩ := hηω hω
      simp only [step, Set.indicator_of_mem hω]
      linarith [mul_le_mul_of_nonneg_left (by nlinarith [hμ.1, hμ.2] :
          C t ω * (μ - η t ω) ≤ μ * c_max) hr,
        show 0 ≤ r ^ 2 * c_max ^ 2 / 8 by positivity]
    · simp only [step, Set.indicator_of_notMem hω]
      exact mul_nonneg hr (mul_nonneg hμ.1 hc_max)
  have hstep_ce : ∀ t < N, P[fun ω ↦ Real.exp (step t ω) | ℱ t] ≤ᵐ[P] fun _ ↦ (1 : ℝ) := by
    intro k hk_lt
    have hAk_k : MeasurableSet[ℱ k] (A k) := hτ_meas k hk_lt
    have hAk_succ : MeasurableSet[ℱ (k + 1)] (A k) := ℱ.mono (Nat.le_succ k) _ hAk_k
    let D : Ω → ℝ := (A k).indicator (fun ω' ↦ C k ω' * (μ - η k ω'))
    have hD_meas : StronglyMeasurable[ℱ (k + 1)] D :=
      ((hC_meas k hk_lt).mul (stronglyMeasurable_const.sub (hη_meas k hk_lt))).indicator hAk_succ
    have hD_mem : ∀ᵐ ω ∂P, D ω ∈ Set.Icc (-(1 - μ) * c_max) (μ * c_max) := by
      filter_upwards [hC_bdd k hk_lt, hη_bdd k hk_lt] with ω hCω hηω
      by_cases hω : ω ∈ A k
      · obtain ⟨hC0, hC1⟩ := hCω hω
        obtain ⟨hη0, hη1⟩ := hηω hω
        simp only [D, Set.indicator_of_mem hω, Set.mem_Icc]
        exact ⟨by nlinarith [hμ.1, hμ.2], by nlinarith [hμ.1, hμ.2]⟩
      · simp only [D, Set.indicator_of_notMem hω, Set.mem_Icc]
        exact ⟨by nlinarith [hμ.2, hc_max], by nlinarith [hμ.1, hc_max]⟩
    have hD_int : Integrable D P :=
      Integrable.of_mem_Icc _ _ (hD_meas.mono (ℱ.le (k + 1))).aemeasurable hD_mem
    have hhoeff := condExp_exp_mul_le_of_mem_Icc (ℱ.le k)
      (by nlinarith [hμ.1, hμ.2, hc_max]) hD_int hD_mem r
    have hD_neg : D = -(A k).indicator (fun ω' ↦ C k ω' * (η k ω' - μ)) := by
      ext ω
      by_cases hω : ω ∈ A k
      · simp [D, Set.indicator_of_mem hω]; ring
      · simp [D, Set.indicator_of_notMem hω]
    have hD_drift : ∀ᵐ ω ∂P, ω ∈ A k → P[D | ℱ k] ω ≤ 0 := by
      rw [hD_neg]
      filter_upwards [condExp_neg ((A k).indicator (fun ω' ↦ C k ω' * (η k ω' - μ))) (ℱ k),
        hdrift k hk_lt] with ω h1 h2 hω
      simp only [Pi.neg_apply] at h1; linarith [h2 hω]
    let κ : ℝ := Real.exp (-r ^ 2 * c_max ^ 2 / 8)
    let G₁ : Ω → ℝ := (A k).indicator (fun ω ↦ κ * Real.exp (r * D ω))
    let G₂ : Ω → ℝ := (A k)ᶜ.indicator (fun _ ↦ (1 : ℝ))
    have hstep_split : (fun ω ↦ Real.exp (step k ω)) = G₁ + G₂ := by
      ext ω
      by_cases hω : ω ∈ A k
      · have hnot : ω ∉ (A k)ᶜ := by simp [hω]
        simp only [step, D, G₁, G₂, κ, Pi.add_apply, Set.indicator_of_mem hω,
          Set.indicator_of_notMem hnot, add_zero, ← Real.exp_add]
        congr 1; ring
      · simp [step, G₁, G₂, Set.indicator_of_notMem hω,
          Set.indicator_of_mem (show ω ∈ (A k)ᶜ from hω)]
    have hexpD_int : Integrable (fun ω ↦ Real.exp (r * D ω)) P :=
      integrable_exp_mul_of_mem_Icc (hD_meas.mono (ℱ.le (k + 1))).aemeasurable hD_mem
    have hG1_int : Integrable G₁ P := (hexpD_int.const_mul κ).indicator (ℱ.le k _ hAk_k)
    have hG2_int : Integrable G₂ P := (integrable_const (1 : ℝ)).indicator (ℱ.le k _ hAk_k.compl)
    have hG2_ce : P[G₂ | ℱ k] = G₂ :=
      condExp_of_stronglyMeasurable (ℱ.le k) (stronglyMeasurable_const.indicator hAk_k.compl)
        hG2_int
    rw [hstep_split]
    filter_upwards [condExp_add hG1_int hG2_int (ℱ k),
      condExp_indicator (hexpD_int.const_mul κ) hAk_k,
      condExp_smul (m := ℱ k) (μ := P) κ (fun ω ↦ Real.exp (r * D ω)),
      hhoeff, hD_drift] with ω hadd hind hsm hh hd
    rw [hadd, Pi.add_apply, hG2_ce]
    dsimp only [G₂]
    by_cases hω : ω ∈ A k
    · have hnot : ω ∉ (A k)ᶜ := by simp [hω]
      have hsm' : P[fun x ↦ κ * Real.exp (r * D x) | ℱ k] ω =
          κ * P[fun x ↦ Real.exp (r * D x) | ℱ k] ω := hsm
      rw [hind, Set.indicator_of_mem hω, Set.indicator_of_notMem hnot, add_zero, hsm']
      refine (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, Real.exp_le_one_iff, show μ * c_max - -(1 - μ) * c_max = c_max by ring]
      linarith [mul_nonpos_of_nonneg_of_nonpos hr (hd hω)]
    · rw [hind, Set.indicator_of_notMem hω, Set.indicator_of_mem (show ω ∈ (A k)ᶜ from hω),
        zero_add]
  obtain ⟨hint, hle⟩ := integral_exp_sum_range_le_one_of_condExp_le_one hstep_meas hstep_bdd
    hstep_ce
  simpa only [hexpArg_eq] using ⟨hint, hle⟩

/-- **Stopped exponential supermartingale MGF bound (localized indicator drift form)**: if `τ ≤ N`
has `ℱ t`-measurable active sets `{ω | t < τ ω}`, `(C t, η t)` are `ℱ (t + 1)`-strongly measurable
and lie in `[0, c_max] × [0, 1]` on `{t < τ}`, `μ ∈ [0, 1]`, and the localized step-efficiency
drift `P[{t < τ}.indicator (C t * (η t - μ)) | ℱ t]` is nonnegative on `{t < τ}`, then for every
`r ≥ 0`,
`∫ ω, Real.exp (r * (∑_{t < τ ω} C t ω * (μ - η t ω)) - r ^ 2 * c_max ^ 2 / 8 * τ ω) ∂P ≤ 1`. -/
theorem integral_exp_stopped_cost_eff_le_one_of_indicator [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N : ℕ} {τ : Ω → ℕ} (hτN : ∀ ω, τ ω ≤ N)
    (hτ_meas : ∀ t < N, MeasurableSet[ℱ t] {ω | t < τ ω}) {C η : ℕ → Ω → ℝ} {c_max μ : ℝ}
    (hc_max : 0 ≤ c_max) (hμ : μ ∈ Set.Icc 0 1)
    (hC_meas : ∀ t < N, StronglyMeasurable[ℱ (t + 1)] (C t))
    (hη_meas : ∀ t < N, StronglyMeasurable[ℱ (t + 1)] (η t))
    (hC_bdd : ∀ t < N, ∀ᵐ ω ∂P, t < τ ω → C t ω ∈ Set.Icc 0 c_max)
    (hη_bdd : ∀ t < N, ∀ᵐ ω ∂P, t < τ ω → η t ω ∈ Set.Icc 0 1)
    (hdrift : ∀ t < N, ∀ᵐ ω ∂P, t < τ ω →
      0 ≤ P[{ω' | t < τ ω'}.indicator (fun ω' ↦ C t ω' * (η t ω' - μ)) | ℱ t] ω)
    {r : ℝ} (hr : 0 ≤ r) :
    ∫ ω, Real.exp (r * (∑ t ∈ Finset.range (τ ω), C t ω * (μ - η t ω)) -
        r ^ 2 * c_max ^ 2 / 8 * (τ ω : ℝ)) ∂P ≤ 1 :=
  (stopped_cost_eff_mgf_aux hτN hτ_meas hc_max hμ hC_meas hη_meas hC_bdd hη_bdd hdrift hr).2

/-- **Stopped cost-weighted step-efficiency tail bound (localized indicator drift form)**: under
the hypotheses of `integral_exp_stopped_cost_eff_le_one_of_indicator` together with `∀ ω, τ ω ≤ U`
and `0 < δ < 1`,
`P.real {ω | ∑_{t < τ ω} C t ω * η t ω < μ * ∑_{t < τ ω} C t ω - c_max * √(U / 2 * log (1 / δ))}`
is at most `δ`. -/
theorem measureReal_stopped_cost_eff_lt_le_of_indicator [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N U : ℕ} {τ : Ω → ℕ} (hτN : ∀ ω, τ ω ≤ N) (hτU : ∀ ω, τ ω ≤ U)
    (hτ_meas : ∀ t < N, MeasurableSet[ℱ t] {ω | t < τ ω}) {C η : ℕ → Ω → ℝ} {c_max μ : ℝ}
    (hc_max : 0 ≤ c_max) (hμ : μ ∈ Set.Icc 0 1)
    (hC_meas : ∀ t < N, StronglyMeasurable[ℱ (t + 1)] (C t))
    (hη_meas : ∀ t < N, StronglyMeasurable[ℱ (t + 1)] (η t))
    (hC_bdd : ∀ t < N, ∀ᵐ ω ∂P, t < τ ω → C t ω ∈ Set.Icc 0 c_max)
    (hη_bdd : ∀ t < N, ∀ᵐ ω ∂P, t < τ ω → η t ω ∈ Set.Icc 0 1)
    (hdrift : ∀ t < N, ∀ᵐ ω ∂P, t < τ ω →
      0 ≤ P[{ω' | t < τ ω'}.indicator (fun ω' ↦ C t ω' * (η t ω' - μ)) | ℱ t] ω)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    P.real {ω | ∑ t ∈ Finset.range (τ ω), C t ω * η t ω <
        μ * (∑ t ∈ Finset.range (τ ω), C t ω) -
          c_max * Real.sqrt ((U : ℝ) / 2 * Real.log (1 / δ))} ≤ δ := by
  have hae_C : ∀ᵐ ω ∂P, ∀ t ∈ Finset.range N, t < τ ω → C t ω ∈ Set.Icc 0 c_max :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun t ht ↦ hC_bdd t (Finset.mem_range.mp ht)
  have hzero : ∀ᵐ ω ∂P, c_max ^ 2 * (τ ω : ℝ) ≤ 0 →
      (∑ t ∈ Finset.range (τ ω), C t ω * η t ω) = 0 ∧
      (∑ t ∈ Finset.range (τ ω), C t ω) = 0 := by
    filter_upwards [hae_C] with ω hω hle
    rcases mul_eq_zero.mp (le_antisymm hle (by positivity)) with hc0 | hτ0
    · have hc_zero : c_max = 0 := sq_eq_zero_iff.mp hc0
      have hall : ∀ t ∈ Finset.range (τ ω), C t ω = 0 := fun t ht ↦ by
        have hlt : t < τ ω := Finset.mem_range.mp ht
        have hmem := hω t (Finset.mem_range.mpr (hlt.trans_le (hτN ω))) hlt
        linarith [hmem.1, hmem.2]
      exact ⟨Finset.sum_eq_zero fun t ht ↦ by rw [hall t ht, zero_mul], Finset.sum_eq_zero hall⟩
    · simp [Nat.cast_eq_zero.mp hτ0]
  have hV : ∀ᵐ ω ∂P, c_max ^ 2 * (τ ω : ℝ) ≤ c_max ^ 2 * (U : ℝ) :=
    ae_of_all _ fun ω ↦ mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hτU ω)) (sq_nonneg _)
  rw [← show Real.sqrt (1 / 2 * Real.log (1 / δ) * (c_max ^ 2 * (U : ℝ))) =
      c_max * Real.sqrt ((U : ℝ) / 2 * Real.log (1 / δ)) by
    rw [show 1 / 2 * Real.log (1 / δ) * (c_max ^ 2 * (U : ℝ)) =
        c_max ^ 2 * ((U : ℝ) / 2 * Real.log (1 / δ)) by ring,
      Real.sqrt_mul (sq_nonneg c_max), Real.sqrt_sq hc_max]]
  refine measureReal_lt_sub_sqrt_le_of_mgf (by positivity) hδ0 hδ1 hzero hV fun r hr ↦ ?_
  have hconv : (fun ω ↦ Real.exp (r * (μ * (∑ t ∈ Finset.range (τ ω), C t ω) -
        ∑ t ∈ Finset.range (τ ω), C t ω * η t ω) - r ^ 2 / 8 * (c_max ^ 2 * (τ ω : ℝ)))) =
      fun ω ↦ Real.exp (r * (∑ t ∈ Finset.range (τ ω), C t ω * (μ - η t ω)) -
        r ^ 2 * c_max ^ 2 / 8 * (τ ω : ℝ)) := by
    ext ω; congr 1
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib,
      show ∑ x ∈ Finset.range (τ ω), (μ * C x ω - C x ω * η x ω) =
        ∑ x ∈ Finset.range (τ ω), C x ω * (μ - η x ω) from
        Finset.sum_congr rfl fun _ _ ↦ by ring]; ring
  rw [hconv]
  exact stopped_cost_eff_mgf_aux hτN hτ_meas hc_max hμ hC_meas hη_meas hC_bdd hη_bdd hdrift hr

/-- **Stopped exponential supermartingale MGF bound** for simultaneously adapted costs and step
efficiencies `(C t, η t)` in `[0, c_max] × [0, 1]` on `{t < τ}` with nonnegative conditional
cost-weighted drift `0 ≤ P[fun ω' ↦ C t ω' * (η t ω' - μ) | ℱ t]` on `{t < τ}`. -/
theorem integral_exp_stopped_cost_eff_le_one [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N : ℕ} {τ : Ω → ℕ} (hτN : ∀ ω, τ ω ≤ N)
    (hτ_meas : ∀ t < N, MeasurableSet[ℱ t] {ω | t < τ ω}) {C η : ℕ → Ω → ℝ} {c_max μ : ℝ}
    (hc_max : 0 ≤ c_max) (hμ : μ ∈ Set.Icc 0 1)
    (hC_meas : ∀ t < N, StronglyMeasurable[ℱ (t + 1)] (C t))
    (hη_meas : ∀ t < N, StronglyMeasurable[ℱ (t + 1)] (η t))
    (hC_bdd : ∀ t < N, ∀ᵐ ω ∂P, t < τ ω → C t ω ∈ Set.Icc 0 c_max)
    (hη_bdd : ∀ t < N, ∀ᵐ ω ∂P, t < τ ω → η t ω ∈ Set.Icc 0 1)
    (h_int : ∀ t < N, Integrable (fun ω ↦ C t ω * (η t ω - μ)) P)
    (hdrift : ∀ t < N, ∀ᵐ ω ∂P, t < τ ω → 0 ≤ P[fun ω' ↦ C t ω' * (η t ω' - μ) | ℱ t] ω)
    {r : ℝ} (hr : 0 ≤ r) :
    ∫ ω, Real.exp (r * (∑ t ∈ Finset.range (τ ω), C t ω * (μ - η t ω)) -
        r ^ 2 * c_max ^ 2 / 8 * (τ ω : ℝ)) ∂P ≤ 1 := by
  refine integral_exp_stopped_cost_eff_le_one_of_indicator hτN hτ_meas hc_max hμ hC_meas hη_meas
    hC_bdd hη_bdd (fun t ht ↦ ?_) hr
  filter_upwards [condExp_indicator (h_int t ht) (hτ_meas t ht), hdrift t ht] with ω h1 h2 hlt
  rw [h1, Set.indicator_of_mem (show ω ∈ {ω' : Ω | t < τ ω'} from hlt)]; exact h2 hlt

/-- **Stopped cost-weighted step-efficiency high-probability lower-tail bound** for simultaneously
adapted `(C t, η t)` in `[0, c_max] × [0, 1]` on `{t < τ}` with `τ ≤ U` and `0 < δ < 1`. -/
theorem measureReal_stopped_cost_eff_lt_le [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N U : ℕ} {τ : Ω → ℕ} (hτN : ∀ ω, τ ω ≤ N) (hτU : ∀ ω, τ ω ≤ U)
    (hτ_meas : ∀ t < N, MeasurableSet[ℱ t] {ω | t < τ ω}) {C η : ℕ → Ω → ℝ} {c_max μ : ℝ}
    (hc_max : 0 ≤ c_max) (hμ : μ ∈ Set.Icc 0 1)
    (hC_meas : ∀ t < N, StronglyMeasurable[ℱ (t + 1)] (C t))
    (hη_meas : ∀ t < N, StronglyMeasurable[ℱ (t + 1)] (η t))
    (hC_bdd : ∀ t < N, ∀ᵐ ω ∂P, t < τ ω → C t ω ∈ Set.Icc 0 c_max)
    (hη_bdd : ∀ t < N, ∀ᵐ ω ∂P, t < τ ω → η t ω ∈ Set.Icc 0 1)
    (h_int : ∀ t < N, Integrable (fun ω ↦ C t ω * (η t ω - μ)) P)
    (hdrift : ∀ t < N, ∀ᵐ ω ∂P, t < τ ω → 0 ≤ P[fun ω' ↦ C t ω' * (η t ω' - μ) | ℱ t] ω)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    P.real {ω | ∑ t ∈ Finset.range (τ ω), C t ω * η t ω <
        μ * (∑ t ∈ Finset.range (τ ω), C t ω) -
          c_max * Real.sqrt ((U : ℝ) / 2 * Real.log (1 / δ))} ≤ δ := by
  refine measureReal_stopped_cost_eff_lt_le_of_indicator hτN hτU hτ_meas hc_max hμ hC_meas hη_meas
    hC_bdd hη_bdd (fun t ht ↦ ?_) hδ0 hδ1
  filter_upwards [condExp_indicator (h_int t ht) (hτ_meas t ht), hdrift t ht] with ω h1 h2 hlt
  rw [h1, Set.indicator_of_mem (show ω ∈ {ω' : Ω | t < τ ω'} from hlt)]; exact h2 hlt

/-- Specialization of `measureReal_stopped_cost_eff_lt_le` when `C t ∈ [0, c_max]` and
`η t ∈ [0, 1]` hold `P`-almost everywhere on `Ω`, discharging integrability automatically. -/
theorem measureReal_stopped_cost_eff_lt_le_of_mem_Icc [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N U : ℕ} {τ : Ω → ℕ} (hτN : ∀ ω, τ ω ≤ N) (hτU : ∀ ω, τ ω ≤ U)
    (hτ_meas : ∀ t < N, MeasurableSet[ℱ t] {ω | t < τ ω}) {C η : ℕ → Ω → ℝ} {c_max μ : ℝ}
    (hc_max : 0 ≤ c_max) (hμ : μ ∈ Set.Icc 0 1)
    (hC_meas : ∀ t < N, StronglyMeasurable[ℱ (t + 1)] (C t))
    (hη_meas : ∀ t < N, StronglyMeasurable[ℱ (t + 1)] (η t))
    (hC_bdd : ∀ t < N, ∀ᵐ ω ∂P, C t ω ∈ Set.Icc 0 c_max)
    (hη_bdd : ∀ t < N, ∀ᵐ ω ∂P, η t ω ∈ Set.Icc 0 1)
    (hdrift : ∀ t < N, ∀ᵐ ω ∂P, t < τ ω → 0 ≤ P[fun ω' ↦ C t ω' * (η t ω' - μ) | ℱ t] ω)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    P.real {ω | ∑ t ∈ Finset.range (τ ω), C t ω * η t ω <
        μ * (∑ t ∈ Finset.range (τ ω), C t ω) -
          c_max * Real.sqrt ((U : ℝ) / 2 * Real.log (1 / δ))} ≤ δ := by
  have h_int : ∀ t < N, Integrable (fun ω ↦ C t ω * (η t ω - μ)) P := fun t ht ↦ by
    refine Integrable.of_bound
      ((((hC_meas t ht).mul ((hη_meas t ht).sub stronglyMeasurable_const)).mono
        (ℱ.le (t + 1)))).aestronglyMeasurable c_max ?_
    filter_upwards [hC_bdd t ht, hη_bdd t ht] with ω hCω hηω
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by nlinarith [hCω.1, hCω.2, hηω.1, hηω.2, hμ.1, hμ.2],
      by nlinarith [hCω.1, hCω.2, hηω.1, hηω.2, hμ.1, hμ.2]⟩
  exact measureReal_stopped_cost_eff_lt_le hτN hτU hτ_meas hc_max hμ hC_meas hη_meas
    (fun t ht ↦ (hC_bdd t ht).mono fun _ hω _ ↦ hω)
    (fun t ht ↦ (hη_bdd t ht).mono fun _ hω _ ↦ hω) h_int hdrift hδ0 hδ1

end StoppedConcentration

end Papers.arxiv_2404_03740

end
