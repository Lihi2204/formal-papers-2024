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

public import Papers.arxiv_2404_03740.StoppedEfficiency

import PaperLib.Probability.Martingale.QueueDrift
import Mathlib.Probability.Distributions.Bernoulli
import Papers.arxiv_2404_03740.MartingaleConcentration
import TauCeti.Probability.Moments.Azuma
import TauCeti.Analysis.SpecialFunctions.Exp.Chord

/-!
# Stopped Predictable-Cost Concentration and Adapted Candidate Pools

This module establishes stopped exponential moment generating function and high-probability
concentration bounds for predictable step costs `C_t` with pathwise squared-cost cap `V_max`,
defines adapted candidate-pool sequences `IsAdaptedPoolSeq`, and constructs non-constant finite
probability-space witnesses for both stopped concentration regimes.

## Main declarations

* `Papers.arxiv_2404_03740.integral_exp_stopped_predictable_cost_eff_le_one`,
  `Papers.arxiv_2404_03740.measureReal_stopped_predictable_cost_eff_lt_le`
* `Papers.arxiv_2404_03740.IsAdaptedPoolSeq`
* `Papers.arxiv_2404_03740.exists_nontrivial_stopped_cost_eff_witness`,
  `Papers.arxiv_2404_03740.exists_nontrivial_stopped_predictable_cost_eff_witness`

## Source correspondence

Supports the predictable-cost and uniform-cost high-probability bounds for `\label{thm:dual}`
(`main.tex:562`) and `\label{thm:random-wssa}` (`main.tex:876, 894`) in
`main.tex` (`arXiv:2404.03740v2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_03740

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

section StoppedConcentration

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

private lemma condExp_exp_predictable_slope_mul_le [IsProbabilityMeasure P]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {s Y : Ω → ℝ} {S_max a b : ℝ}
    (hs_meas : StronglyMeasurable[m] s) (hs_nonneg : ∀ ω, 0 ≤ s ω) (hs_le : ∀ ω, s ω ≤ S_max)
    (ha : a ≤ 0) (hb : 0 ≤ b) (hba : b - a = 1)
    (hY_int : Integrable Y P) (hY_mem : ∀ᵐ ω ∂P, Y ω ∈ Set.Icc a b)
    (hY_ce : P[Y | m] ≤ᵐ[P] 0) (hexp_int : Integrable (fun ω ↦ Real.exp (s ω * Y ω)) P) :
    P[fun ω ↦ Real.exp (s ω * Y ω) | m] ≤ᵐ[P] fun ω ↦ Real.exp (s ω ^ 2 / 8) := by
  have hab : a < b := by linarith
  let c₀ : Ω → ℝ := fun ω ↦ b * Real.exp (s ω * a) - a * Real.exp (s ω * b)
  let c₁ : Ω → ℝ := fun ω ↦ Real.exp (s ω * b) - Real.exp (s ω * a)
  have hc0_meas : StronglyMeasurable[m] c₀ :=
    ((Real.continuous_exp.comp_stronglyMeasurable (hs_meas.mul_const a)).const_mul b).sub
      ((Real.continuous_exp.comp_stronglyMeasurable (hs_meas.mul_const b)).const_mul a)
  have hc1_meas : StronglyMeasurable[m] c₁ :=
    (Real.continuous_exp.comp_stronglyMeasurable (hs_meas.mul_const b)).sub
      (Real.continuous_exp.comp_stronglyMeasurable (hs_meas.mul_const a))
  have hc1_nonneg : ∀ ω, 0 ≤ c₁ ω := fun ω ↦ by
    dsimp only [c₁]; rw [sub_nonneg, Real.exp_le_exp]; nlinarith [hs_nonneg ω, ha, hb]
  have hc0_int : Integrable c₀ P := by
    refine Integrable.of_bound (hc0_meas.mono hm).aestronglyMeasurable
      (b * 1 + (-a) * Real.exp (S_max * b)) (ae_of_all _ fun ω ↦ ?_)
    have hexpa : Real.exp (s ω * a) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (hs_nonneg ω) ha)
    have hexpb : Real.exp (s ω * b) ≤ Real.exp (S_max * b) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hs_le ω) hb)
    have hc0_pos : 0 ≤ c₀ ω := by
      dsimp only [c₀]; nlinarith [Real.exp_pos (s ω * a), Real.exp_pos (s ω * b), ha, hb]
    rw [Real.norm_of_nonneg hc0_pos]; dsimp only [c₀]; nlinarith
  have hc1Y_int : Integrable (c₁ * Y) P := by
    rw [mul_comm]
    refine hY_int.mul_bdd (c := Real.exp (S_max * b))
      (hc1_meas.mono hm).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hc1_nonneg ω)]; dsimp only [c₁]
    linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hs_le ω) hb),
      Real.exp_pos (s ω * a)]
  have hexp_le : (fun ω ↦ Real.exp (s ω * Y ω)) ≤ᵐ[P] c₀ + c₁ * Y :=
    hY_mem.mono fun ω hYω ↦ by
      have hch := Real.exp_mul_le_add_mul hab hYω (s ω)
      rwa [hba, div_one, div_one] at hch
  filter_upwards [condExp_mono (m := m) hexp_int (hc0_int.add hc1Y_int) hexp_le,
    condExp_add hc0_int hc1Y_int m,
    condExp_mul_of_stronglyMeasurable_left hc1_meas hc1Y_int hY_int,
    hY_ce] with ω hm_ω hadd hmul hyd
  rw [condExp_of_stronglyMeasurable hm hc0_meas hc0_int] at hadd
  rw [hadd, Pi.add_apply, hmul, Pi.mul_apply] at hm_ω
  have hchord := TauCeti.Probability.chord_le_exp ha hb hab (s ω)
  rw [hba, div_one, show ((‖(1 : ℝ)‖₊ / 2) ^ 2 : ℝ) * s ω ^ 2 / 2 = s ω ^ 2 / 8 by
    simp only [nnNorm_one, NNReal.coe_one]; ring] at hchord
  linarith [mul_nonpos_of_nonneg_of_nonpos (hc1_nonneg ω) hyd]

private lemma condExp_exp_predictable_step_le_one [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {k : ℕ} {A : Set Ω} (hAk_k : MeasurableSet[ℱ k] A)
    {Ck ηk : Ω → ℝ} {c_max μ r : ℝ} (hc_max : 0 ≤ c_max) (hμ : μ ∈ Set.Icc 0 1) (hr : 0 ≤ r)
    (hCk_meas : StronglyMeasurable[ℱ k] Ck) (hηk_meas : StronglyMeasurable[ℱ (k + 1)] ηk)
    (hCk_bdd : ∀ᵐ ω ∂P, ω ∈ A → Ck ω ∈ Set.Icc 0 c_max)
    (hηk_bdd : ∀ᵐ ω ∂P, ω ∈ A → ηk ω ∈ Set.Icc 0 1)
    (hdrift : ∀ᵐ ω ∂P, ω ∈ A → μ ≤ P[ηk | ℱ k] ω) :
    P[fun ω ↦ Real.exp (A.indicator
      (fun ω' ↦ r * (Ck ω' * (μ - ηk ω')) - r ^ 2 / 8 * Ck ω' ^ 2) ω) | ℱ k] ≤ᵐ[P]
      fun _ ↦ (1 : ℝ) := by
  let step : Ω → ℝ := A.indicator fun ω' ↦ r * (Ck ω' * (μ - ηk ω')) - r ^ 2 / 8 * Ck ω' ^ 2
  have hAk_succ : MeasurableSet[ℱ (k + 1)] A := ℱ.mono (Nat.le_succ k) _ hAk_k
  have hCk_succ : StronglyMeasurable[ℱ (k + 1)] Ck := hCk_meas.mono (ℱ.mono (Nat.le_succ k))
  have hstep_meas : StronglyMeasurable[ℱ (k + 1)] step :=
    (((hCk_succ.mul (stronglyMeasurable_const.sub hηk_meas)).const_mul r).sub
      ((hCk_succ.pow 2).const_mul (r ^ 2 / 8))).indicator hAk_succ
  have hexp_step_int : Integrable (fun ω ↦ Real.exp (step ω)) P := by
    refine Integrable.of_bound
      (Real.continuous_exp.comp_stronglyMeasurable
        (hstep_meas.mono (ℱ.le (k + 1)))).aestronglyMeasurable (Real.exp (r * (μ * c_max))) ?_
    filter_upwards [hCk_bdd, hηk_bdd] with ω hCω hηω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    by_cases hAω : ω ∈ A
    · obtain ⟨hC0, hC1⟩ := hCω hAω
      obtain ⟨hη0, hη1⟩ := hηω hAω
      simp only [step, Set.indicator_of_mem hAω]
      linarith [mul_le_mul_of_nonneg_left (by nlinarith [hμ.1, hμ.2] :
          Ck ω * (μ - ηk ω) ≤ μ * c_max) hr, show 0 ≤ r ^ 2 / 8 * Ck ω ^ 2 by positivity]
    · simp only [step, Set.indicator_of_notMem hAω]; exact mul_nonneg hr (mul_nonneg hμ.1 hc_max)
  by_cases hη_int : Integrable ηk P
  · let C_tr : Ω → ℝ := A.indicator fun ω ↦ max 0 (min c_max (Ck ω))
    let s : Ω → ℝ := fun ω ↦ r * C_tr ω
    let Yk : Ω → ℝ := A.indicator ((fun _ ↦ μ) - ηk)
    have hs_meas : StronglyMeasurable[ℱ k] s :=
      (((continuous_const.max (continuous_const.min continuous_id)).comp_stronglyMeasurable
        hCk_meas).indicator hAk_k).const_mul r
    have hs_nonneg : ∀ ω, 0 ≤ s ω := fun ω ↦ by
      by_cases hω : ω ∈ A
      · simp only [s, C_tr, Set.indicator_of_mem hω]; exact mul_nonneg hr (le_max_left _ _)
      · simp [s, C_tr, Set.indicator_of_notMem hω]
    have hs_le : ∀ ω, s ω ≤ r * c_max := fun ω ↦ by
      by_cases hω : ω ∈ A
      · simp only [s, C_tr, Set.indicator_of_mem hω]
        exact mul_le_mul_of_nonneg_left (max_le hc_max (min_le_left _ _)) hr
      · simp only [s, C_tr, Set.indicator_of_notMem hω, mul_zero]; exact mul_nonneg hr hc_max
    have hstep_ae : (fun ω ↦ Real.exp (step ω)) =ᵐ[P]
        fun ω ↦ Real.exp (-s ω ^ 2 / 8) * Real.exp (s ω * Yk ω) := by
      filter_upwards [hCk_bdd] with ω hCω
      by_cases hω : ω ∈ A
      · obtain ⟨hC0, hC1⟩ := hCω hω
        have hCtr_eq : C_tr ω = Ck ω := by
          simp [C_tr, Set.indicator_of_mem hω, min_eq_right hC1, max_eq_right hC0]
        simp only [step, s, Yk, Pi.sub_apply, Set.indicator_of_mem hω, hCtr_eq, ← Real.exp_add]
        congr 1; ring
      · simp [step, s, C_tr, Yk, Set.indicator_of_notMem hω]
    have hYk_mem : ∀ᵐ ω ∂P, Yk ω ∈ Set.Icc (-(1 - μ)) μ := by
      filter_upwards [hηk_bdd] with ω hηω
      by_cases hω : ω ∈ A
      · obtain ⟨hη0, hη1⟩ := hηω hω
        simp only [Yk, Pi.sub_apply, Set.indicator_of_mem hω, Set.mem_Icc]
        exact ⟨by linarith, by linarith⟩
      · simp only [Yk, Set.indicator_of_notMem hω, Set.mem_Icc]
        exact ⟨by linarith [hμ.2], hμ.1⟩
    have hYk_int : Integrable Yk P := ((integrable_const μ).sub hη_int).indicator (ℱ.le k _ hAk_k)
    have hYk_ce : P[Yk | ℱ k] ≤ᵐ[P] 0 := by
      filter_upwards [condExp_indicator ((integrable_const μ).sub hη_int) hAk_k,
        condExp_sub (integrable_const μ) hη_int (ℱ k), hdrift] with ω h1 h2 h3
      rw [condExp_const (ℱ.le k)] at h2
      change P[A.indicator ((fun _ ↦ μ) - ηk) | ℱ k] ω ≤ 0; rw [h1]
      by_cases hω : ω ∈ A
      · rw [Set.indicator_of_mem hω, h2]; simp only [Pi.sub_apply]; linarith [h3 hω]
      · simp [Set.indicator_of_notMem hω]
    have hexp_sY_int : Integrable (fun ω ↦ Real.exp (s ω * Yk ω)) P := by
      refine Integrable.of_bound
        ((Real.continuous_exp.comp_stronglyMeasurable
          ((hs_meas.mono (ℱ.mono (Nat.le_succ k))).mul
            ((stronglyMeasurable_const.sub hηk_meas).indicator hAk_succ))).mono
          (ℱ.le (k + 1))).aestronglyMeasurable
        (Real.exp (r * c_max * μ)) (hYk_mem.mono fun ω hYω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      exact (mul_le_mul_of_nonneg_left hYω.2 (hs_nonneg ω)).trans
        (mul_le_mul_of_nonneg_right (hs_le ω) hμ.1)
    have hce_sY := condExp_exp_predictable_slope_mul_le (ℱ.le k) hs_meas hs_nonneg hs_le
      (by linarith [hμ.2]) hμ.1 (by ring) hYk_int hYk_mem hYk_ce hexp_sY_int
    let w : Ω → ℝ := fun ω ↦ Real.exp (-s ω ^ 2 / 8)
    have hw_meas : StronglyMeasurable[ℱ k] w :=
      (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-x ^ 2 / 8)).comp_stronglyMeasurable hs_meas
    filter_upwards [condExp_congr_ae hstep_ae,
      condExp_mul_of_stronglyMeasurable_left hw_meas (hexp_step_int.congr hstep_ae) hexp_sY_int,
      hce_sY] with ω hcongr hp hs_le_ω
    rw [hcongr]; change P[w * fun ω' ↦ Real.exp (s ω' * Yk ω') | ℱ k] ω ≤ 1; rw [hp, Pi.mul_apply]
    refine (mul_le_mul_of_nonneg_left hs_le_ω (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, show -s ω ^ 2 / 8 + s ω ^ 2 / 8 = 0 by ring, Real.exp_zero]
  · have hce0 : P[ηk | ℱ k] = 0 := condExp_of_not_integrable hη_int
    by_cases hμ0 : μ = 0
    · have hpt : (fun ω ↦ Real.exp (step ω)) ≤ᵐ[P] fun _ ↦ (1 : ℝ) := by
        filter_upwards [hCk_bdd, hηk_bdd] with ω hCω hηω
        rw [Real.exp_le_one_iff]
        by_cases hω : ω ∈ A
        · obtain ⟨hC0, _⟩ := hCω hω; obtain ⟨hη0, _⟩ := hηω hω
          simp only [step, hμ0, zero_sub, Set.indicator_of_mem hω]
          linarith [mul_nonpos_of_nonneg_of_nonpos hr (by nlinarith : Ck ω * -ηk ω ≤ 0),
            show 0 ≤ r ^ 2 / 8 * Ck ω ^ 2 by positivity]
        · simp [step, Set.indicator_of_notMem hω]
      simpa [condExp_const (ℱ.le k)] using
        condExp_mono (m := ℱ k) hexp_step_int (integrable_const 1) hpt
    · have hμ_pos : 0 < μ := lt_of_le_of_ne hμ.1 (Ne.symm hμ0)
      have hae1 : (fun ω ↦ Real.exp (step ω)) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
        filter_upwards [hdrift] with ω hω
        have hnotA : ω ∉ A := fun hmem ↦ by linarith [show μ ≤ 0 by simpa [hce0] using hω hmem]
        simp [step, Set.indicator_of_notMem hnotA]
      filter_upwards [condExp_congr_ae hae1] with ω hω; rw [hω, condExp_const (ℱ.le k)]

private lemma stopped_predictable_cost_eff_mgf_aux [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N : ℕ} {τ : Ω → ℕ} (hτN : ∀ ω, τ ω ≤ N)
    (hτ_meas : ∀ t < N, MeasurableSet[ℱ t] {ω | t < τ ω}) {C η : ℕ → Ω → ℝ} {c_max μ : ℝ}
    (hc_max : 0 ≤ c_max) (hμ : μ ∈ Set.Icc 0 1)
    (hC_meas : ∀ t < N, StronglyMeasurable[ℱ t] (C t))
    (hη_meas : ∀ t < N, StronglyMeasurable[ℱ (t + 1)] (η t))
    (hC_bdd : ∀ t < N, ∀ᵐ ω ∂P, t < τ ω → C t ω ∈ Set.Icc 0 c_max)
    (hη_bdd : ∀ t < N, ∀ᵐ ω ∂P, t < τ ω → η t ω ∈ Set.Icc 0 1)
    (hdrift : ∀ t < N, ∀ᵐ ω ∂P, t < τ ω → μ ≤ P[η t | ℱ t] ω) {r : ℝ} (hr : 0 ≤ r) :
    let expArg : Ω → ℝ := fun ω ↦
      r * (∑ t ∈ Finset.range (τ ω), C t ω * (μ - η t ω)) -
        r ^ 2 / 8 * (∑ t ∈ Finset.range (τ ω), C t ω ^ 2)
    Integrable (fun ω ↦ Real.exp (expArg ω)) P ∧ ∫ ω, Real.exp (expArg ω) ∂P ≤ 1 := by
  let A : ℕ → Set Ω := fun t ↦ {ω | t < τ ω}
  let step : ℕ → Ω → ℝ := fun t ω ↦
    (A t).indicator (fun ω' ↦ r * (C t ω' * (μ - η t ω')) - r ^ 2 / 8 * C t ω' ^ 2) ω
  have hexpArg_eq : ∀ ω,
      r * (∑ t ∈ Finset.range (τ ω), C t ω * (μ - η t ω)) -
        r ^ 2 / 8 * (∑ t ∈ Finset.range (τ ω), C t ω ^ 2) = ∑ t ∈ Finset.range N, step t ω :=
    fun ω ↦ by
      rw [sum_range_stopped_eq_sum_range_indicator hτN (fun t ω' ↦ C t ω' * (μ - η t ω')) ω,
        sum_range_stopped_eq_sum_range_indicator hτN (fun t ω' ↦ C t ω' ^ 2) ω,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases ht : ω ∈ A t
      · dsimp only [A, step] at ht ⊢; simp [Set.indicator_of_mem ht]
      · dsimp only [A, step] at ht ⊢; simp [Set.indicator_of_notMem ht]
  have hstep_meas : ∀ t < N, StronglyMeasurable[ℱ (t + 1)] (step t) := fun t ht ↦ by
    have hCk_succ : StronglyMeasurable[ℱ (t + 1)] (C t) :=
      (hC_meas t ht).mono (ℱ.mono (Nat.le_succ t))
    exact (((hCk_succ.mul (stronglyMeasurable_const.sub (hη_meas t ht))).const_mul r).sub
      ((hCk_succ.pow 2).const_mul (r ^ 2 / 8))).indicator (ℱ.mono (Nat.le_succ t) _ (hτ_meas t ht))
  have hstep_bdd : ∀ t < N, ∀ᵐ ω ∂P, step t ω ≤ r * (μ * c_max) := fun t ht ↦ by
    filter_upwards [hC_bdd t ht, hη_bdd t ht] with ω hCω hηω
    by_cases hAω : ω ∈ A t
    · obtain ⟨hC0, hC1⟩ := hCω hAω; obtain ⟨hη0, hη1⟩ := hηω hAω
      simp only [step, Set.indicator_of_mem hAω]
      linarith [mul_le_mul_of_nonneg_left (by nlinarith [hμ.1, hμ.2] :
          C t ω * (μ - η t ω) ≤ μ * c_max) hr, show 0 ≤ r ^ 2 / 8 * C t ω ^ 2 by positivity]
    · simp only [step, Set.indicator_of_notMem hAω]; exact mul_nonneg hr (mul_nonneg hμ.1 hc_max)
  have hstep_ce : ∀ t < N, P[fun ω ↦ Real.exp (step t ω) | ℱ t] ≤ᵐ[P] fun _ ↦ (1 : ℝ) :=
    fun t ht ↦ condExp_exp_predictable_step_le_one (hτ_meas t ht) hc_max hμ hr
      (hC_meas t ht) (hη_meas t ht) (hC_bdd t ht) (hη_bdd t ht) (hdrift t ht)
  obtain ⟨hint, hle⟩ := integral_exp_sum_range_le_one_of_condExp_le_one hstep_meas hstep_bdd
    hstep_ce
  simpa only [hexpArg_eq] using ⟨hint, hle⟩

/-- **Stopped exponential supermartingale MGF bound for predictable costs**: if `C t` is
`ℱ t`-strongly measurable and bounded in `[0, c_max]` on `{t < τ}`, `η t` is
`ℱ (t + 1)`-strongly measurable and bounded in `[0, 1]` on `{t < τ}` with conditional step
efficiency `μ ≤ P[η t | ℱ t]` on `{t < τ}` (`μ ∈ [0, 1]`), then for every `r ≥ 0`,
`∫ ω, Real.exp (r * (∑_{t < τ ω} C t ω * (μ - η t ω)) - r ^ 2 / 8 * ∑_{t < τ ω} C t ω ^ 2) ∂P`
is at most `1`. -/
theorem integral_exp_stopped_predictable_cost_eff_le_one [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N : ℕ} {τ : Ω → ℕ} (hτN : ∀ ω, τ ω ≤ N)
    (hτ_meas : ∀ t < N, MeasurableSet[ℱ t] {ω | t < τ ω}) {C η : ℕ → Ω → ℝ} {c_max μ : ℝ}
    (hc_max : 0 ≤ c_max) (hμ : μ ∈ Set.Icc 0 1)
    (hC_meas : ∀ t < N, StronglyMeasurable[ℱ t] (C t))
    (hη_meas : ∀ t < N, StronglyMeasurable[ℱ (t + 1)] (η t))
    (hC_bdd : ∀ t < N, ∀ᵐ ω ∂P, t < τ ω → C t ω ∈ Set.Icc 0 c_max)
    (hη_bdd : ∀ t < N, ∀ᵐ ω ∂P, t < τ ω → η t ω ∈ Set.Icc 0 1)
    (hdrift : ∀ t < N, ∀ᵐ ω ∂P, t < τ ω → μ ≤ P[η t | ℱ t] ω) {r : ℝ} (hr : 0 ≤ r) :
    ∫ ω, Real.exp (r * (∑ t ∈ Finset.range (τ ω), C t ω * (μ - η t ω)) -
        r ^ 2 / 8 * (∑ t ∈ Finset.range (τ ω), C t ω ^ 2)) ∂P ≤ 1 :=
  (stopped_predictable_cost_eff_mgf_aux hτN hτ_meas hc_max hμ hC_meas hη_meas hC_bdd hη_bdd
    hdrift hr).2

/-- **Stopped predictable-cost step-efficiency high-probability lower-tail bound**: under the
hypotheses of `integral_exp_stopped_predictable_cost_eff_le_one`, if the stopped squared-cost sum
satisfies `∑_{t < τ ω} C t ω ^ 2 ≤ V_max` `P`-almost everywhere (`0 ≤ V_max`), then for every
`0 < δ < 1`,
`P.real {ω | ∑_{t < τ ω} C t ω * η t ω < μ * ∑_{t < τ ω} C t ω - √(1 / 2 * log (1 / δ) * V_max)}`
is at most `δ`. -/
theorem measureReal_stopped_predictable_cost_eff_lt_le [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N : ℕ} {τ : Ω → ℕ} (hτN : ∀ ω, τ ω ≤ N)
    (hτ_meas : ∀ t < N, MeasurableSet[ℱ t] {ω | t < τ ω}) {C η : ℕ → Ω → ℝ} {c_max μ V_max : ℝ}
    (hc_max : 0 ≤ c_max) (hμ : μ ∈ Set.Icc 0 1) (hV_nonneg : 0 ≤ V_max)
    (hC_meas : ∀ t < N, StronglyMeasurable[ℱ t] (C t))
    (hη_meas : ∀ t < N, StronglyMeasurable[ℱ (t + 1)] (η t))
    (hC_bdd : ∀ t < N, ∀ᵐ ω ∂P, t < τ ω → C t ω ∈ Set.Icc 0 c_max)
    (hη_bdd : ∀ t < N, ∀ᵐ ω ∂P, t < τ ω → η t ω ∈ Set.Icc 0 1)
    (hdrift : ∀ t < N, ∀ᵐ ω ∂P, t < τ ω → μ ≤ P[η t | ℱ t] ω)
    (hV : ∀ᵐ ω ∂P, ∑ t ∈ Finset.range (τ ω), C t ω ^ 2 ≤ V_max)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    P.real {ω | ∑ t ∈ Finset.range (τ ω), C t ω * η t ω <
        μ * (∑ t ∈ Finset.range (τ ω), C t ω) -
          Real.sqrt (1 / 2 * Real.log (1 / δ) * V_max)} ≤ δ := by
  have hzero : ∀ᵐ ω ∂P, (∑ t ∈ Finset.range (τ ω), C t ω ^ 2) ≤ 0 →
      (∑ t ∈ Finset.range (τ ω), C t ω * η t ω) = 0 ∧
      (∑ t ∈ Finset.range (τ ω), C t ω) = 0 :=
    ae_of_all _ fun ω hω ↦ by
      have hall : ∀ t ∈ Finset.range (τ ω), C t ω = 0 := fun t ht ↦
        sq_eq_zero_iff.mp (le_antisymm
          ((Finset.single_le_sum (fun i _ ↦ sq_nonneg (C i ω)) ht).trans hω) (sq_nonneg _))
      exact ⟨Finset.sum_eq_zero fun t ht ↦ by rw [hall t ht, zero_mul], Finset.sum_eq_zero hall⟩
  refine measureReal_lt_sub_sqrt_le_of_mgf hV_nonneg hδ0 hδ1 hzero hV fun r hr ↦ ?_
  have hconv : (fun ω ↦ Real.exp (r * (μ * (∑ t ∈ Finset.range (τ ω), C t ω) -
        ∑ t ∈ Finset.range (τ ω), C t ω * η t ω) -
        r ^ 2 / 8 * (∑ t ∈ Finset.range (τ ω), C t ω ^ 2))) =
      fun ω ↦ Real.exp (r * (∑ t ∈ Finset.range (τ ω), C t ω * (μ - η t ω)) -
        r ^ 2 / 8 * (∑ t ∈ Finset.range (τ ω), C t ω ^ 2)) := by
    ext ω; congr 1
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib,
      show ∑ x ∈ Finset.range (τ ω), (μ * C x ω - C x ω * η x ω) =
        ∑ x ∈ Finset.range (τ ω), C x ω * (μ - η x ω) from
        Finset.sum_congr rfl fun _ _ ↦ by ring]
  rw [hconv]
  exact stopped_predictable_cost_eff_mgf_aux hτN hτ_meas hc_max hμ hC_meas hη_meas hC_bdd hη_bdd
    hdrift hr

end StoppedConcentration

/-! ### Non-vacuity witnesses for stopped efficiency concentration -/

section StoppedWitnesses

/-- Non-constant finite probability space witness on `Bool` realizing both
`integral_exp_stopped_cost_eff_le_one` and `measureReal_stopped_cost_eff_lt_le` with genuinely
fluctuating `(0, 1]`-valued step efficiencies (`η 0 true ≠ η 0 false`) and co-fluctuating
step costs (`C 0 true ≠ C 0 false`) around `μ = 3 / 4`. -/
theorem exists_nontrivial_stopped_cost_eff_witness :
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (τ : Bool → ℕ) (C η : ℕ → Bool → ℝ),
      IsProbabilityMeasure P ∧ (∀ ω, τ ω ≤ 1) ∧
      (∀ t < 1, MeasurableSet[ℱ t] {ω | t < τ ω}) ∧ (∀ t ω, η t ω ∈ Set.Ioc 0 1) ∧
      η 0 true ≠ η 0 false ∧ C 0 true ≠ C 0 false ∧
      (∀ t < 1, StronglyMeasurable[ℱ (t + 1)] (C t)) ∧
      (∀ t < 1, StronglyMeasurable[ℱ (t + 1)] (η t)) ∧
      (∀ t < 1, ∀ᵐ ω ∂P, t < τ ω → C t ω ∈ Set.Icc 0 1) ∧
      (∀ t < 1, Integrable (fun ω ↦ C t ω * (η t ω - 3 / 4)) P) ∧
      (∀ t < 1, ∀ᵐ ω ∂P, t < τ ω → 0 ≤ P[fun ω' ↦ C t ω' * (η t ω' - 3 / 4) | ℱ t] ω) ∧
      (∀ r : ℝ, 0 ≤ r →
        ∫ ω, Real.exp (r * (∑ t ∈ Finset.range (τ ω), C t ω * (3 / 4 - η t ω)) -
          r ^ 2 * (1 : ℝ) ^ 2 / 8 * (τ ω : ℝ)) ∂P ≤ 1) ∧
      (∀ δ : ℝ, 0 < δ → δ < 1 →
        P.real {ω | ∑ t ∈ Finset.range (τ ω), C t ω * η t ω <
          (3 / 4 : ℝ) * (∑ t ∈ Finset.range (τ ω), C t ω) -
            1 * Real.sqrt (((1 : ℕ) : ℝ) / 2 * Real.log (1 / δ))} ≤ δ) := by
  let P : Measure Bool := azumaCounterexampleMeasure
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    processFiltration azumaCounterexampleObs measurable_azumaCounterexampleObs
  let τ : Bool → ℕ := fun _ ↦ 1
  let C : ℕ → Bool → ℝ := fun _ b ↦ if b then 1 else 1 / 2
  let η : ℕ → Bool → ℝ := fun _ b ↦ if b then 1 else 1 / 2
  have hτN : ∀ ω, τ ω ≤ 1 := fun _ ↦ le_rfl
  have hτ_meas : ∀ t < 1, MeasurableSet[ℱ t] {ω | t < τ ω} := fun t ht ↦ by
    obtain rfl : t = 0 := Nat.lt_one_iff.mp ht
    rw [show {ω : Bool | 0 < τ ω} = Set.univ by ext b; simp [τ]]
    exact @MeasurableSet.univ Bool (ℱ 0)
  have hη_Ioc : ∀ t ω, η t ω ∈ Set.Ioc 0 1 := fun _ b ↦ by cases b <;> norm_num [η]
  have hC_meas : ∀ t < 1, StronglyMeasurable[ℱ (t + 1)] (C t) :=
    fun t _ ↦ stronglyMeasurable_azumaCounterexampleObs_succ (C t) t
  have hη_meas : ∀ t < 1, StronglyMeasurable[ℱ (t + 1)] (η t) :=
    fun t _ ↦ stronglyMeasurable_azumaCounterexampleObs_succ (η t) t
  have hC_bdd : ∀ t < 1, ∀ᵐ ω ∂P, t < τ ω → C t ω ∈ Set.Icc 0 1 := fun _ _ ↦
    ae_of_all _ fun b _ ↦ by cases b <;> norm_num [C]
  have hη_bdd : ∀ t < 1, ∀ᵐ ω ∂P, t < τ ω → η t ω ∈ Set.Icc 0 1 := fun t _ ↦
    ae_of_all _ fun b _ ↦ Set.Ioc_subset_Icc_self (hη_Ioc t b)
  have h_int : ∀ t < 1, Integrable (fun ω ↦ C t ω * (η t ω - 3 / 4)) P := fun _ _ ↦ by
    dsimp only [P]; rw [azumaCounterexampleMeasure_def]; exact integrable_bernoulliMeasure _ _ _ _
  have hdrift : ∀ t < 1, ∀ᵐ ω ∂P, t < τ ω →
      0 ≤ P[fun ω' ↦ C t ω' * (η t ω' - 3 / 4) | ℱ t] ω := fun t ht ↦ by
    obtain rfl : t = 0 := Nat.lt_one_iff.mp ht
    rw [show ℱ 0 = ⊥ from processFiltration_azumaCounterexampleObs_zero, condExp_bot]
    refine ae_of_all _ fun _ _ ↦ ?_
    dsimp only [P, C, η]; rw [azumaCounterexampleMeasure_def, integral_bernoulliMeasure]; norm_num
  have hμ : (3 / 4 : ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num
  exact ⟨P, ℱ, τ, C, η, inferInstance, hτN, hτ_meas, hη_Ioc, by norm_num [η], by norm_num [C],
    hC_meas, hη_meas, hC_bdd, h_int, hdrift,
    fun _ hr ↦ integral_exp_stopped_cost_eff_le_one hτN hτ_meas zero_le_one hμ hC_meas hη_meas
      hC_bdd hη_bdd h_int hdrift hr,
    fun _ hδ0 hδ1 ↦ measureReal_stopped_cost_eff_lt_le hτN hτN hτ_meas zero_le_one hμ hC_meas
      hη_meas hC_bdd hη_bdd h_int hdrift hδ0 hδ1⟩

/-- Non-constant finite probability space witness on `Bool` realizing both
`integral_exp_stopped_predictable_cost_eff_le_one` and
`measureReal_stopped_predictable_cost_eff_lt_le` with predictable step cost `C 0 = 2`,
variance cap `V_max = 4`, and genuinely fluctuating `(0, 1]`-valued step efficiency
`η 0 true ≠ η 0 false` around `μ = 3 / 4`. -/
theorem exists_nontrivial_stopped_predictable_cost_eff_witness :
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (τ : Bool → ℕ) (C η : ℕ → Bool → ℝ),
      IsProbabilityMeasure P ∧ (∀ ω, τ ω ≤ 1) ∧
      (∀ t < 1, MeasurableSet[ℱ t] {ω | t < τ ω}) ∧ (∀ t ω, η t ω ∈ Set.Ioc 0 1) ∧
      η 0 true ≠ η 0 false ∧ (∀ t < 1, StronglyMeasurable[ℱ t] (C t)) ∧
      (∀ t < 1, StronglyMeasurable[ℱ (t + 1)] (η t)) ∧
      (∀ t < 1, ∀ᵐ ω ∂P, t < τ ω → C t ω ∈ Set.Icc 0 2) ∧
      (∀ t < 1, ∀ᵐ ω ∂P, t < τ ω → (3 / 4 : ℝ) ≤ P[η t | ℱ t] ω) ∧
      (∀ᵐ ω ∂P, ∑ t ∈ Finset.range (τ ω), C t ω ^ 2 ≤ 4) ∧
      (∀ r : ℝ, 0 ≤ r →
        ∫ ω, Real.exp (r * (∑ t ∈ Finset.range (τ ω), C t ω * (3 / 4 - η t ω)) -
          r ^ 2 / 8 * (∑ t ∈ Finset.range (τ ω), C t ω ^ 2)) ∂P ≤ 1) ∧
      (∀ δ : ℝ, 0 < δ → δ < 1 →
        P.real {ω | ∑ t ∈ Finset.range (τ ω), C t ω * η t ω <
          (3 / 4 : ℝ) * (∑ t ∈ Finset.range (τ ω), C t ω) -
            Real.sqrt (1 / 2 * Real.log (1 / δ) * 4)} ≤ δ) := by
  let P : Measure Bool := azumaCounterexampleMeasure
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    processFiltration azumaCounterexampleObs measurable_azumaCounterexampleObs
  let τ : Bool → ℕ := fun _ ↦ 1
  let C : ℕ → Bool → ℝ := fun _ _ ↦ 2
  let η : ℕ → Bool → ℝ := fun _ b ↦ if b then 1 else 1 / 2
  have hτN : ∀ ω, τ ω ≤ 1 := fun _ ↦ le_rfl
  have hτ_meas : ∀ t < 1, MeasurableSet[ℱ t] {ω | t < τ ω} := fun t ht ↦ by
    obtain rfl : t = 0 := Nat.lt_one_iff.mp ht
    rw [show {ω : Bool | 0 < τ ω} = Set.univ by ext b; simp [τ]]
    exact @MeasurableSet.univ Bool (ℱ 0)
  have hη_Ioc : ∀ t ω, η t ω ∈ Set.Ioc 0 1 := fun _ b ↦ by cases b <;> norm_num [η]
  have hC_meas : ∀ t < 1, StronglyMeasurable[ℱ t] (C t) := fun _ _ ↦ stronglyMeasurable_const
  have hη_meas : ∀ t < 1, StronglyMeasurable[ℱ (t + 1)] (η t) :=
    fun t _ ↦ stronglyMeasurable_azumaCounterexampleObs_succ (η t) t
  have hC_bdd : ∀ t < 1, ∀ᵐ ω ∂P, t < τ ω → C t ω ∈ Set.Icc 0 2 := fun _ _ ↦
    ae_of_all _ fun _ _ ↦ by norm_num [C]
  have hη_bdd : ∀ t < 1, ∀ᵐ ω ∂P, t < τ ω → η t ω ∈ Set.Icc 0 1 := fun t _ ↦
    ae_of_all _ fun b _ ↦ Set.Ioc_subset_Icc_self (hη_Ioc t b)
  have hdrift : ∀ t < 1, ∀ᵐ ω ∂P, t < τ ω → (3 / 4 : ℝ) ≤ P[η t | ℱ t] ω := fun t ht ↦ by
    obtain rfl : t = 0 := Nat.lt_one_iff.mp ht
    rw [show ℱ 0 = ⊥ from processFiltration_azumaCounterexampleObs_zero, condExp_bot]
    refine ae_of_all _ fun _ _ ↦ ?_
    dsimp only [P, η]; rw [azumaCounterexampleMeasure_def, integral_bernoulliMeasure]; norm_num
  have hV : ∀ᵐ ω ∂P, ∑ t ∈ Finset.range (τ ω), C t ω ^ 2 ≤ 4 :=
    ae_of_all _ fun _ ↦ by simp [τ, C]; norm_num
  have hμ : (3 / 4 : ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num
  exact ⟨P, ℱ, τ, C, η, inferInstance, hτN, hτ_meas, hη_Ioc, by norm_num [η], hC_meas, hη_meas,
    hC_bdd, hdrift, hV,
    fun _ hr ↦ integral_exp_stopped_predictable_cost_eff_le_one hτN hτ_meas (by norm_num) hμ
      hC_meas hη_meas hC_bdd hη_bdd hdrift hr,
    fun _ hδ0 hδ1 ↦ measureReal_stopped_predictable_cost_eff_lt_le hτN hτ_meas (by norm_num)
      hμ (by norm_num) hC_meas hη_meas hC_bdd hη_bdd hdrift hV hδ0 hδ1⟩

end StoppedWitnesses

/-- A sequence of random candidate pools `R : ℕ → Ω → Finset E` is adapted to `ℱ` if every level
set `{ω | R t ω = s}` belongs to `ℱ (t + 1)`. -/
@[expose] def IsAdaptedPoolSeq {Ω E : Type*} [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℕ mΩ)
    (R : ℕ → Ω → Finset E) : Prop :=
  ∀ (t : ℕ) (s : Finset E), MeasurableSet[ℱ (t + 1)] {ω | R t ω = s}

/-- Definitional characterization of `IsAdaptedPoolSeq`. -/
theorem isAdaptedPoolSeq_def {Ω E : Type*} [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℕ mΩ)
    (R : ℕ → Ω → Finset E) :
    IsAdaptedPoolSeq ℱ R = ∀ (t : ℕ) (s : Finset E), MeasurableSet[ℱ (t + 1)] {ω | R t ω = s} := rfl

@[simp, grind =] theorem isAdaptedPoolSeq_iff {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℕ mΩ} {R : ℕ → Ω → Finset E} :
    IsAdaptedPoolSeq ℱ R ↔ ∀ (t : ℕ) (s : Finset E), MeasurableSet[ℱ (t + 1)] {ω | R t ω = s} :=
  Iff.rfl


end Papers.arxiv_2404_03740

end
