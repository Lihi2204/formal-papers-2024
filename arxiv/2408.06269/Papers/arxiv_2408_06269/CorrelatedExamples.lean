module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihad Fahs, Ibrahim Abou-Faycal, Ibrahim
   Issa, "Testing the Isotropic Cauchy Hypothesis", arXiv:2408.06269 (v1),
   https://arxiv.org/abs/2408.06269, DOI: https://doi.org/10.3390/e26121084. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Probability.Distributions.Uniform.Basic

import TauCeti.Probability.Density

/-!
# Correlated Hypotheses Examples (Appendix B, Examples 1 and 3)

Formalization of Examples 1 and 3 in Appendix B (`\label{app:corr}`) of Fahs, Abou-Faycal, and
Issa (`arXiv:2408.06269v1`): Example 1 (fair i.i.d. Bernoulli vs. correlated mixture) and
Example 3 (uniform $[0, 1]^n$ vs. a piecewise-constant density on $[0, 1]^n$), including
maximum-likelihood characterizations, Bayesian risk optimality under equal priors, and exact and
asymptotic error probabilities. Example 2 (Beta-Binomial $\mathcal{BB}(n, 1, 1)$) is formalized
in `BetaBinomialExample.lean` and `BetaBinomialAsymptotics.lean`.

## Main declarations

- `ex1H0`, `ex1H1`, `ex1_ml_iff`, `ex1_bayes_risk_optimal`, `ex1PFalseAlarm_eq`, `ex1PMiss_eq`,
  `tendsto_ex1PFalseAlarm`, `tendsto_ex1PMiss`: Example 1 measures, ML/MAP optimality, and error
  probabilities.
- `ex3H0`, `ex3H1`, `ex3_ml_iff`, `ex3_bayes_risk_optimal`, `ex3PFalseAlarm_eq`, `ex3PMiss_eq`:
  Example 3 uniform vs. piecewise-constant model, Bayesian optimality, and error probabilities.

## Source correspondence

- `Arxiv.tex` lines 1294–1327 and 1435–1473 (`\label{app:corr}`, Appendix B Examples 1 and 3).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal unitInterval

namespace Papers.arxiv_2408_06269

/-! ### Example 1: Bernoulli mixture on `Fin n → Bool` -/

/-- Fair coin parameter `1 / 2` in `unitInterval`. -/
def halfUnitInterval : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
/-- Unfolding lemma for `halfUnitInterval`. -/
theorem halfUnitInterval_def : halfUnitInterval = ⟨1 / 2, by norm_num, by norm_num⟩ := by rfl
/-- Evaluation lemma for `(halfUnitInterval : ℝ)`. -/
@[simp] theorem halfUnitInterval_coe : (halfUnitInterval : ℝ) = 1 / 2 := by rfl
/-- Null hypothesis `H₀` in Example 1: `n` i.i.d. fair Bernoulli(`1 / 2`) trials. -/
def ex1H0 (n : ℕ) : Measure (Fin n → Bool) :=
  Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false halfUnitInterval
/-- Unfolding lemma for `ex1H0`. -/
theorem ex1H0_def (n : ℕ) :
    ex1H0 n = Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false halfUnitInterval := by rfl
/-- Alternative hypothesis `H₁` in Example 1: mixture of all-equal fair coin and i.i.d. fair. -/
def ex1H1 (n : ℕ) (α : ℝ) : Measure (Fin n → Bool) :=
  ENNReal.ofReal α • (bernoulliMeasure true false halfUnitInterval).map (fun b (_ : Fin n) ↦ b) +
    ENNReal.ofReal (1 - α) • ex1H0 n
/-- Unfolding lemma for `ex1H1`. -/
theorem ex1H1_def (n : ℕ) (α : ℝ) : ex1H1 n α =
    ENNReal.ofReal α • (bernoulliMeasure true false halfUnitInterval).map
      (fun b (_ : Fin n) ↦ b) + ENNReal.ofReal (1 - α) • ex1H0 n := by rfl
/-- `ex1H0 n` is a probability measure. -/
instance isProbabilityMeasure_ex1H0 (n : ℕ) : IsProbabilityMeasure (ex1H0 n) := by
  rw [ex1H0_def]; infer_instance
/-- `ex1H1 n α` is a probability measure for `α ∈ [0, 1]`. -/
theorem isProbabilityMeasure_ex1H1 (n : ℕ) {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    IsProbabilityMeasure (ex1H1 n α) := ⟨by
  rw [ex1H1_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.map_apply .of_discrete MeasurableSet.univ, Set.preimage_univ, measure_univ,
    measure_univ, mul_one, mul_one, ← ENNReal.ofReal_add hα.1 (sub_nonneg.mpr hα.2)]; simp⟩
/-- ML/MAP acceptance region for `H₁` in Example 1: all coordinates coincide. -/
def ex1DecisionH1 (n : ℕ) : Set (Fin n → Bool) := {x | ∀ i j : Fin n, x i = x j}
/-- Membership characterization for `ex1DecisionH1`. -/
@[simp] theorem mem_ex1DecisionH1_iff (n : ℕ) (x : Fin n → Bool) :
    x ∈ ex1DecisionH1 n ↔ ∀ i j : Fin n, x i = x j := Iff.rfl
/-- Measurability of `ex1DecisionH1`. -/
theorem measurableSet_ex1DecisionH1 (n : ℕ) : MeasurableSet (ex1DecisionH1 n) := .of_discrete

private lemma bernoulli_half_real_singleton (b : Bool) :
    (bernoulliMeasure true false halfUnitInterval).real {b} = 1 / 2 := by
  cases b
  · rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by simp) rfl]
    simp; norm_num
  · rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _) rfl (by simp)]
    simp
/-- Every sequence `x : Fin n → Bool` has mass `(1 / 2) ^ n` under `ex1H0 n`. -/
theorem ex1H0_real_singleton (n : ℕ) (x : Fin n → Bool) :
    (ex1H0 n).real {x} = (1 / 2 : ℝ) ^ n := by
  rw [ex1H0_def, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  simp [fun i : Fin n ↦ show (bernoulliMeasure true false halfUnitInterval {x i}).toReal = 1 / 2 by
    simpa [measureReal_def] using bernoulli_half_real_singleton (x i)]
/-- Every sequence `x : Fin n → Bool` (`1 ≤ n`) has explicit mass under `ex1H1 n α`. -/
theorem ex1H1_real_singleton {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : α ∈ Set.Icc 0 1)
    (x : Fin n → Bool) : (ex1H1 n α).real {x} = if ∀ i j : Fin n, x i = x j then
      α / 2 + (1 - α) * (1 / 2 : ℝ) ^ n else (1 - α) * (1 / 2 : ℝ) ^ n := by
  have hm : ((bernoulliMeasure true false halfUnitInterval).map
      (fun b (_ : Fin n) ↦ b)).real {x} = if ∀ i j : Fin n, x i = x j then 1 / 2 else 0 := by
    rw [measureReal_def, Measure.map_apply .of_discrete (measurableSet_singleton x)]
    split_ifs with hx
    · rw [show (fun b (_ : Fin n) ↦ b) ⁻¹' {x} = {x ⟨0, hn⟩} by
        ext b; simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff]
        exact ⟨fun h ↦ h ⟨0, hn⟩, fun h i ↦ h.trans (hx ⟨0, hn⟩ i)⟩,
        ← measureReal_def, bernoulli_half_real_singleton]
    · simp [show (fun b (_ : Fin n) ↦ b) ⁻¹' {x} = ∅ by
        ext b; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false]; exact fun hb ↦ hx fun i j ↦ by rw [← hb]]
  have : IsProbabilityMeasure ((bernoulliMeasure true false halfUnitInterval).map
      (fun (b : Bool) (_ : Fin n) ↦ b)) :=
    ⟨by rw [Measure.map_apply .of_discrete MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  rw [ex1H1_def, measureReal_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hα.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hα.2), ← measureReal_def, ← measureReal_def, hm,
    ex1H0_real_singleton]; split_ifs <;> ring
/-- For `2 ≤ n` and `α ∈ (0, 1)`, the ML decision rule chooses `H₁` iff `x ∈ ex1DecisionH1 n`. -/
theorem ex1_ml_iff {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (x : Fin n → Bool) :
    (ex1H0 n).real {x} ≤ (ex1H1 n α).real {x} ↔ x ∈ ex1DecisionH1 n := by
  rw [ex1H0_real_singleton, ex1H1_real_singleton (by omega) ⟨hα.1.le, hα.2.le⟩,
    mem_ex1DecisionH1_iff]
  have hp : (1 / 2 : ℝ) ^ n ≤ 1 / 4 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans (by norm_num)
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
  split_ifs with hx
  · exact iff_of_true (by nlinarith [hα.1]) hx
  · refine iff_of_false ?_ hx; push Not; nlinarith [hα.1]
/-- Optimal Bayesian risk of `ex1DecisionH1 n` under equal priors for `2 ≤ n` and `α ∈ (0, 1)`. -/
theorem ex1_bayes_risk_optimal {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (D : Set (Fin n → Bool)) :
    1 / 2 * (ex1H0 n).real (ex1DecisionH1 n) + 1 / 2 * (ex1H1 n α).real (ex1DecisionH1 n)ᶜ ≤
      1 / 2 * (ex1H0 n).real D + 1 / 2 * (ex1H1 n α).real Dᶜ := by classical
  have : IsProbabilityMeasure (ex1H1 n α) := isProbabilityMeasure_ex1H1 n ⟨hα.1.le, hα.2.le⟩
  have hsum : ∀ (μ : Measure (Fin n → Bool)) [IsFiniteMeasure μ] (S : Set (Fin n → Bool)),
      μ.real S = ∑ x : Fin n → Bool, if x ∈ S then μ.real {x} else 0 := by
    intro μ _ S
    rw [measureReal_def, ← Finset.sum_filter]
    conv_lhs => rw [show S = ⋃ x ∈ Finset.univ.filter (· ∈ S), ({x} : Set _) by ext y; simp]
    rw [measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun _ _ ↦ measurableSet_singleton _), ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]; rfl
  rw [hsum _ (ex1DecisionH1 n), hsum _ (ex1DecisionH1 n)ᶜ, hsum _ D, hsum _ Dᶜ,
    ← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ ?_) (by norm_num)
  have hml := ex1_ml_iff hn hα x
  by_cases hx1 : x ∈ ex1DecisionH1 n <;> by_cases hx2 : x ∈ D <;>
    simp only [hx1, hx2, Set.mem_compl_iff, not_true_eq_false, not_false_eq_true, ↓reduceIte,
      add_zero, zero_add, le_refl]
  · exact hml.mpr hx1
  · linarith [mt hml.mp hx1]
/-- False-alarm probability `P_F` in Example 1. -/
def ex1PFalseAlarm (n : ℕ) : ℝ := (ex1H0 n).real (ex1DecisionH1 n)
/-- Unfolding lemma for `ex1PFalseAlarm`. -/
theorem ex1PFalseAlarm_def (n : ℕ) : ex1PFalseAlarm n = (ex1H0 n).real (ex1DecisionH1 n) := by rfl
/-- Missed-detection probability `1 - P_D` in Example 1. -/
def ex1PMiss (n : ℕ) (α : ℝ) : ℝ := (ex1H1 n α).real (ex1DecisionH1 n)ᶜ
/-- Unfolding lemma for `ex1PMiss`. -/
theorem ex1PMiss_def (n : ℕ) (α : ℝ) : ex1PMiss n α = (ex1H1 n α).real (ex1DecisionH1 n)ᶜ := by rfl

private lemma ex1DecisionH1_measureReal {n : ℕ} (hn : 1 ≤ n) (μ : Measure (Fin n → Bool))
    [IsFiniteMeasure μ] :
    μ.real (ex1DecisionH1 n) = μ.real {(fun _ ↦ true)} + μ.real {(fun _ ↦ false)} := by
  have hp : ex1DecisionH1 n = {(fun _ ↦ true), (fun _ ↦ false)} := by
    ext x; simp only [mem_ex1DecisionH1_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, by rintro (rfl | rfl) i j <;> rfl⟩
    cases h0 : x ⟨0, hn⟩ <;> [right; left] <;> (ext i; rw [hx i ⟨0, hn⟩, h0])
  rw [hp, Set.insert_eq, measureReal_def, measure_union (Set.disjoint_singleton.mpr fun h ↦ by
    simpa using congrFun h ⟨0, hn⟩) (measurableSet_singleton _),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,
    ← measureReal_def]
/-- Exact false-alarm probability `P_F = (1 / 2) ^ (n - 1)` for `1 ≤ n`. -/
theorem ex1PFalseAlarm_eq {n : ℕ} (hn : 1 ≤ n) : ex1PFalseAlarm n = (1 / 2 : ℝ) ^ (n - 1) := by
  rw [ex1PFalseAlarm_def, ex1DecisionH1_measureReal hn, ex1H0_real_singleton, ex1H0_real_singleton,
    show (1 / 2 : ℝ) ^ n = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n - 1) by
      rw [← pow_succ', Nat.sub_add_cancel hn]]; ring
/-- Exact missed-detection probability `1 - P_D = (1 - α) * (1 - (1 / 2) ^ (n - 1))` (`1 ≤ n`). -/
theorem ex1PMiss_eq {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    ex1PMiss n α = (1 - α) * (1 - (1 / 2 : ℝ) ^ (n - 1)) := by
  have : IsProbabilityMeasure (ex1H1 n α) := isProbabilityMeasure_ex1H1 n hα
  rw [ex1PMiss_def, measureReal_compl (measurableSet_ex1DecisionH1 n), probReal_univ,
    ex1DecisionH1_measureReal hn, ex1H1_real_singleton hn hα, ex1H1_real_singleton hn hα,
    ite_eq_left_iff.mpr (fun h ↦ absurd (fun _ _ ↦ rfl) h),
    ite_eq_left_iff.mpr (fun h ↦ absurd (fun _ _ ↦ rfl) h),
    show (1 / 2 : ℝ) ^ n = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n - 1) by
      rw [← pow_succ', Nat.sub_add_cancel hn]]; ring
/-- `ex1PFalseAlarm n` converges to `0` as `n → ∞`. -/
theorem tendsto_ex1PFalseAlarm : Tendsto ex1PFalseAlarm atTop (𝓝 0) :=
  ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
    (tendsto_sub_atTop_nat 1)).congr'
    (eventually_ge_atTop 1 |>.mono fun _ hn ↦ (ex1PFalseAlarm_eq hn).symm)
/-- `ex1PMiss n α` converges to `1 - α` as `n → ∞` (which is positive for `α < 1`). -/
theorem tendsto_ex1PMiss {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    Tendsto (fun n ↦ ex1PMiss n α) atTop (𝓝 (1 - α)) := by
  have hp : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n - 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).comp
      (tendsto_sub_atTop_nat 1)
  have hlim : Tendsto (fun n : ℕ ↦ (1 - α) * (1 - (1 / 2 : ℝ) ^ (n - 1))) atTop (𝓝 (1 - α)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hp).const_mul (1 - α)
  exact hlim.congr' (eventually_ge_atTop 1 |>.mono fun _ hn ↦ (ex1PMiss_eq hn hα).symm)

/-! ### Example 3: Continuous laws on `[0, 1]^n` -/

/-- Null hypothesis `H₀` in Example 3: `n` i.i.d. `Uniform[0, 1]` coordinates on `Fin n → ℝ`. -/
def ex3H0 (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1
/-- Unfolding lemma for `ex3H0`. -/
theorem ex3H0_def (n : ℕ) :
    ex3H0 n = Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1 := by rfl
/-- Alternative density `p_n` in Example 3, supported on `[0, 1]^n`. -/
def ex3PDF (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  if (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) then
    (if ‖x‖ ≤ (n : ℝ) ^ (-(1 : ℝ) / n) then (n : ℝ) - Real.sqrt n
      else Real.sqrt n / ((n : ℝ) - 1))
  else 0
/-- Unfolding lemma for `ex3PDF`. -/
theorem ex3PDF_def (n : ℕ) (x : Fin n → ℝ) : ex3PDF n x =
    if (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) then
      (if ‖x‖ ≤ (n : ℝ) ^ (-(1 : ℝ) / n) then (n : ℝ) - Real.sqrt n
        else Real.sqrt n / ((n : ℝ) - 1))
    else 0 := by rfl
/-- Alternative hypothesis `H₁` in Example 3 with Lebesgue density `ex3PDF n`. -/
def ex3H1 (n : ℕ) : Measure (Fin n → ℝ) :=
  volume.withDensity fun x ↦ ENNReal.ofReal (ex3PDF n x)
/-- Unfolding lemma for `ex3H1`. -/
theorem ex3H1_def (n : ℕ) :
    ex3H1 n = volume.withDensity fun x ↦ ENNReal.ofReal (ex3PDF n x) := by rfl
/-- `ex3H0 n` is a probability measure. -/
instance isProbabilityMeasure_ex3H0 (n : ℕ) : IsProbabilityMeasure (ex3H0 n) := by
  rw [ex3H0_def]; infer_instance
/-- `ex3H0 n` equals Lebesgue volume restricted to the unit cube `[0, 1]^n`. -/
theorem ex3H0_eq_restrict (n : ℕ) :
    ex3H0 n = volume.restrict {x : Fin n → ℝ | ∀ i, x i ∈ Set.Icc 0 1} := by
  rw [ex3H0_def]
  simp only [TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one,
    one_smul]
  rw [← Measure.restrict_pi_pi, ← MeasureTheory.volume_pi]
  refine Measure.restrict_congr_set ?_
  have hpi : (Set.univ.pi fun _ : Fin n ↦ Set.Ioc (0 : ℝ) 1) =ᵐ[volume]
      Set.Icc (0 : Fin n → ℝ) 1 := by
    rw [MeasureTheory.volume_pi]; exact Measure.univ_pi_Ioc_ae_eq_Icc
  have heq : Set.Icc (0 : Fin n → ℝ) 1 = {x : Fin n → ℝ | ∀ i, x i ∈ Set.Icc 0 1} := by
    ext x; simp [Pi.le_def, forall_and]
  rw [← heq]
  exact hpi

private lemma ex3_accept_eq_Icc {n : ℕ} (hn : 3 ≤ n) :
    {x : Fin n → ℝ | (∀ i, x i ∈ Set.Icc 0 1) ∧ ‖x‖ ≤ (n : ℝ) ^ (-(1 : ℝ) / n)} =
      Set.Icc (0 : Fin n → ℝ) (fun _ ↦ (n : ℝ) ^ (-(1 : ℝ) / n)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hr_pos : 0 < (n : ℝ) ^ (-(1 : ℝ) / n) := by positivity
  have hr_le : (n : ℝ) ^ (-(1 : ℝ) / n) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_Icc, Pi.le_def, Pi.zero_apply]
  rw [pi_norm_le_iff_of_nonneg hr_pos.le]
  refine ⟨fun ⟨hx, hnorm⟩ ↦ ⟨fun i ↦ (hx i).1, fun i ↦ ?_⟩, fun ⟨h0, hr⟩ ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · simpa [Real.norm_eq_abs, abs_of_nonneg (hx i).1] using hnorm i
  · exact ⟨h0 i, (hr i).trans hr_le⟩
  · simpa [Real.norm_eq_abs, abs_of_nonneg (h0 i)] using hr i

/-- Volume of the acceptance cube `{x ∈ [0, 1]^n | ‖x‖ ≤ n ^ (-1 / n)}` is `1 / n` (`3 ≤ n`). -/
theorem volume_ex3Accept {n : ℕ} (hn : 3 ≤ n) :
    volume {x : Fin n → ℝ | (∀ i, x i ∈ Set.Icc 0 1) ∧ ‖x‖ ≤ (n : ℝ) ^ (-(1 : ℝ) / n)} =
      ENNReal.ofReal (1 / (n : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by positivity
  rw [ex3_accept_eq_Icc hn, Real.volume_Icc_pi]
  simp only [Pi.zero_apply, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow (rpow_nonneg hn0.le _), ← Real.rpow_mul_natCast hn0.le]
  rw [show (-(1 : ℝ) / n) * n = -1 by field_simp, Real.rpow_neg_one, one_div]

private lemma ex3H1_apply {n : ℕ} (hn : 3 ≤ n) {s : Set (Fin n → ℝ)} (hs : MeasurableSet s) :
    ex3H1 n s = ENNReal.ofReal ((n : ℝ) - Real.sqrt n) *
        volume ({x : Fin n → ℝ | (∀ i, x i ∈ Set.Icc 0 1) ∧
          ‖x‖ ≤ (n : ℝ) ^ (-(1 : ℝ) / n)} ∩ s) +
      ENNReal.ofReal (Real.sqrt n / ((n : ℝ) - 1)) *
        volume (({x : Fin n → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} \
          {x : Fin n → ℝ | (∀ i, x i ∈ Set.Icc 0 1) ∧
            ‖x‖ ≤ (n : ℝ) ^ (-(1 : ℝ) / n)}) ∩ s) := by
  let C : Set (Fin n → ℝ) := {x | ∀ i, x i ∈ Set.Icc 0 1}
  let B : Set (Fin n → ℝ) := {x | (∀ i, x i ∈ Set.Icc 0 1) ∧ ‖x‖ ≤ (n : ℝ) ^ (-(1 : ℝ) / n)}
  have hC_eq : C = Set.Icc (0 : Fin n → ℝ) 1 := by ext x; simp [C, Pi.le_def, forall_and]
  have hC : MeasurableSet C := hC_eq ▸ measurableSet_Icc
  have hB : MeasurableSet B := by rw [show B = _ from ex3_accept_eq_Icc hn]; exact measurableSet_Icc
  have hpt : (fun x ↦ ENNReal.ofReal (ex3PDF n x)) = fun x ↦
      B.indicator (fun _ ↦ ENNReal.ofReal ((n : ℝ) - Real.sqrt n)) x +
        (C \ B).indicator (fun _ ↦ ENNReal.ofReal (Real.sqrt n / ((n : ℝ) - 1))) x := by
    funext x
    by_cases hxC : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1
    · by_cases hxN : ‖x‖ ≤ (n : ℝ) ^ (-(1 : ℝ) / n)
      · have hxB : x ∈ B := ⟨hxC, hxN⟩; have hxCB : x ∉ C \ B := fun h ↦ h.2 hxB
        rw [ex3PDF_def, ite_eq_left_iff.mpr (fun h ↦ absurd hxC h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hxN h), Set.indicator_of_mem hxB,
          Set.indicator_of_notMem hxCB, add_zero]
      · have hxB : x ∉ B := fun h ↦ hxN h.2; have hxCB : x ∈ C \ B := ⟨hxC, hxB⟩
        rw [ex3PDF_def, ite_eq_left_iff.mpr (fun h ↦ absurd hxC h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hxN), Set.indicator_of_notMem hxB,
          Set.indicator_of_mem hxCB, zero_add]
    · have hxB : x ∉ B := fun h ↦ hxC h.1; have hxCB : x ∉ C \ B := fun h ↦ hxC h.1
      rw [ex3PDF_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hxC), ENNReal.ofReal_zero,
        Set.indicator_of_notMem hxB, Set.indicator_of_notMem hxCB, add_zero]
  rw [ex3H1_def, withDensity_apply _ hs, hpt,
    lintegral_add_left (measurable_const.indicator hB),
    setLIntegral_indicator hB, setLIntegral_indicator (hC.diff hB),
    setLIntegral_const, setLIntegral_const]

private lemma volume_ex3_cube_diff {n : ℕ} (hn : 3 ≤ n) :
    volume ({x : Fin n → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} \
      {x : Fin n → ℝ | (∀ i, x i ∈ Set.Icc 0 1) ∧ ‖x‖ ≤ (n : ℝ) ^ (-(1 : ℝ) / n)}) =
      ENNReal.ofReal (1 - 1 / (n : ℝ)) := by
  let C : Set (Fin n → ℝ) := {x | ∀ i, x i ∈ Set.Icc 0 1}
  let B : Set (Fin n → ℝ) := {x | (∀ i, x i ∈ Set.Icc 0 1) ∧ ‖x‖ ≤ (n : ℝ) ^ (-(1 : ℝ) / n)}
  have hC_vol : volume C = 1 := by
    have hC_eq : C = Set.Icc (0 : Fin n → ℝ) 1 := by ext x; simp [C, Pi.le_def, forall_and]
    rw [hC_eq, Real.volume_Icc_pi]; simp
  have hB : MeasurableSet B := by rw [show B = _ from ex3_accept_eq_Icc hn]; exact measurableSet_Icc
  have hBC : B ⊆ C := fun _ hx ↦ hx.1
  rw [measure_sdiff hBC hB.nullMeasurableSet
    (by rw [volume_ex3Accept hn]; exact ENNReal.ofReal_ne_top),
    hC_vol, volume_ex3Accept hn, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 (by positivity)]

/-- `ex3H1 n` is a probability measure for `3 ≤ n`. -/
theorem isProbabilityMeasure_ex3H1 {n : ℕ} (hn : 3 ≤ n) : IsProbabilityMeasure (ex3H1 n) := by
  refine ⟨?_⟩
  rw [ex3H1_apply hn MeasurableSet.univ, Set.inter_univ, Set.inter_univ,
    volume_ex3Accept hn, volume_ex3_cube_diff hn]
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq : Real.sqrt n ≤ n := by
    nlinarith [Real.sqrt_nonneg n, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ n)]
  have hsub1 : 0 ≤ 1 - 1 / (n : ℝ) :=
    sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity))
  have hdiv : 0 ≤ Real.sqrt n / ((n : ℝ) - 1) := div_nonneg (Real.sqrt_nonneg _) (by linarith)
  rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hsq), ← ENNReal.ofReal_mul hdiv,
    ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hsq) (by positivity)) (mul_nonneg hdiv hsub1),
    ← ENNReal.ofReal_one]
  congr 1; field_simp [show (n : ℝ) - 1 ≠ 0 by linarith]; ring

/-- On `[0, 1]^n` (`3 ≤ n`), the ML rule `1 ≤ p_n(x)` reduces to `‖x‖ ≤ n ^ (-1 / n)`. -/
theorem ex3_ml_iff {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    1 ≤ ex3PDF n x ↔ ‖x‖ ≤ (n : ℝ) ^ (-(1 : ℝ) / n) := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq_lt : Real.sqrt n < (n : ℝ) - 1 := Real.sqrt_lt' (by linarith) |>.mpr (by nlinarith)
  by_cases hnorm : ‖x‖ ≤ (n : ℝ) ^ (-(1 : ℝ) / n)
  · rw [ex3PDF_def, ite_eq_left_iff.mpr (fun h ↦ absurd hx h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hnorm h)]
    exact iff_of_true (by linarith) hnorm
  · rw [ex3PDF_def, ite_eq_left_iff.mpr (fun h ↦ absurd hx h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnorm)]
    exact iff_of_false (not_le.mpr ((div_lt_one (by linarith)).mpr hsq_lt)) hnorm

/-- Optimal Bayesian risk of `{x | ‖x‖ ≤ n ^ (-1 / n)}` under equal priors (`3 ≤ n`). -/
theorem ex3_bayes_risk_optimal {n : ℕ} (hn : 3 ≤ n) {D : Set (Fin n → ℝ)}
    (hD : MeasurableSet D) :
    1 / 2 * (ex3H0 n).real {x | ‖x‖ ≤ (n : ℝ) ^ (-(1 : ℝ) / n)} +
        1 / 2 * (ex3H1 n).real {x | ¬ ‖x‖ ≤ (n : ℝ) ^ (-(1 : ℝ) / n)} ≤
      1 / 2 * (ex3H0 n).real D + 1 / 2 * (ex3H1 n).real Dᶜ := by
  let C : Set (Fin n → ℝ) := {x | ∀ i, x i ∈ Set.Icc 0 1}
  let B₀ : Set (Fin n → ℝ) := {x | ‖x‖ ≤ (n : ℝ) ^ (-(1 : ℝ) / n)}
  let B : Set (Fin n → ℝ) := {x | (∀ i, x i ∈ Set.Icc 0 1) ∧ ‖x‖ ≤ (n : ℝ) ^ (-(1 : ℝ) / n)}
  have hC_eq : C = Set.Icc (0 : Fin n → ℝ) 1 := by ext x; simp [C, Pi.le_def, forall_and]
  have hC : MeasurableSet C := hC_eq ▸ measurableSet_Icc
  have hB : MeasurableSet B := by rw [show B = _ from ex3_accept_eq_Icc hn]; exact measurableSet_Icc
  have hB₀ : MeasurableSet B₀ := measurableSet_le continuous_norm.measurable measurable_const
  have hBC : B ⊆ C := fun _ hx ↦ hx.1
  have hC_vol : volume C = 1 := by rw [hC_eq, Real.volume_Icc_pi]; simp
  have hfin : ∀ S : Set (Fin n → ℝ), S ⊆ C → volume S ≠ ⊤ := fun S hSC ↦
    ne_top_of_le_ne_top (by rw [hC_vol]; exact ENNReal.one_ne_top) (measure_mono hSC)
  have hsplit : ∀ S : Set (Fin n → ℝ), S ⊆ C → MeasurableSet S →
      volume.real S = volume.real (S ∩ D) + volume.real (S ∩ Dᶜ) := by
    intro S hSC hS
    have hdisj : Disjoint (S ∩ D) (S ∩ Dᶜ) :=
      Set.disjoint_left.mpr fun _ ⟨_, hd⟩ ⟨_, hnd⟩ ↦ hnd hd
    have heq : S = (S ∩ D) ∪ (S ∩ Dᶜ) := by ext x; simp
    conv_lhs => rw [heq]
    rw [measureReal_def, measure_union hdisj (hS.inter hD.compl),
      ENNReal.toReal_add (hfin _ (Set.inter_subset_left.trans hSC))
        (hfin _ (Set.inter_subset_left.trans hSC)), ← measureReal_def, ← measureReal_def]
  have h0_eq : ∀ S : Set (Fin n → ℝ), MeasurableSet S →
      (ex3H0 n).real S = volume.real (B ∩ S) + volume.real ((C \ B) ∩ S) := by
    intro S hS
    have hset : S ∩ C = (B ∩ S) ∪ ((C \ B) ∩ S) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff, C, B]; tauto
    have hdisj : Disjoint (B ∩ S) ((C \ B) ∩ S) :=
      Set.disjoint_left.mpr fun _ ⟨hxB, _⟩ ⟨⟨_, hxnB⟩, _⟩ ↦ hxnB hxB
    rw [measureReal_def, ex3H0_eq_restrict, Measure.restrict_apply hS, hset,
      measure_union hdisj ((hC.diff hB).inter hS),
      ENNReal.toReal_add (hfin _ (Set.inter_subset_left.trans hBC))
        (hfin _ (Set.inter_subset_left.trans Set.sdiff_subset)),
      ← measureReal_def, ← measureReal_def]
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq_lt : Real.sqrt n < (n : ℝ) - 1 := Real.sqrt_lt' (by linarith) |>.mpr (by nlinarith)
  have hsub : 0 ≤ (n : ℝ) - Real.sqrt n := by linarith
  have hdiv : 0 ≤ Real.sqrt n / ((n : ℝ) - 1) := div_nonneg (Real.sqrt_nonneg _) (by linarith)
  have h1_eq : ∀ S : Set (Fin n → ℝ), MeasurableSet S →
      (ex3H1 n).real S = ((n : ℝ) - Real.sqrt n) * volume.real (B ∩ S) +
        (Real.sqrt n / ((n : ℝ) - 1)) * volume.real ((C \ B) ∩ S) := by
    intro S hS
    rw [measureReal_def, ex3H1_apply hn hS,
      ENNReal.toReal_add
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (hfin _ (Set.inter_subset_left.trans hBC)))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (hfin _ (Set.inter_subset_left.trans Set.sdiff_subset))),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hsub,
      ENNReal.toReal_ofReal hdiv, ← measureReal_def, ← measureReal_def]
  have hB_B0 : B ∩ B₀ = B := by ext x; simp [B, B₀]
  have hCB_B0 : (C \ B) ∩ B₀ = ∅ := by ext x; simp [C, B, B₀]; tauto
  have hB_B0c : B ∩ B₀ᶜ = ∅ := by ext x; simp [B, B₀]
  have hCB_B0c : (C \ B) ∩ B₀ᶜ = C \ B := by ext x; simp [C, B, B₀]; tauto
  change 1 / 2 * (ex3H0 n).real B₀ + 1 / 2 * (ex3H1 n).real B₀ᶜ ≤
    1 / 2 * (ex3H0 n).real D + 1 / 2 * (ex3H1 n).real Dᶜ
  rw [h0_eq B₀ hB₀, h1_eq B₀ᶜ hB₀.compl, h0_eq D hD, h1_eq Dᶜ hD.compl,
    hB_B0, hCB_B0, hB_B0c, hCB_B0c, measureReal_empty, add_zero, mul_zero, zero_add,
    hsplit B hBC hB, hsplit (C \ B) Set.sdiff_subset (hC.diff hB)]
  have hterm1 : 0 ≤ ((n : ℝ) - Real.sqrt n - 1) * volume.real (B ∩ Dᶜ) :=
    mul_nonneg (by linarith) measureReal_nonneg
  have hterm2 : 0 ≤ (1 - Real.sqrt n / ((n : ℝ) - 1)) * volume.real ((C \ B) ∩ D) :=
    mul_nonneg (sub_nonneg.mpr ((div_le_one (by linarith)).mpr hsq_lt.le)) measureReal_nonneg
  linarith

/-- False-alarm probability in Example 3: `P_F = 1 / n` for `3 ≤ n`. -/
theorem ex3PFalseAlarm_eq {n : ℕ} (hn : 3 ≤ n) :
    (ex3H0 n).real {x | ‖x‖ ≤ (n : ℝ) ^ (-(1 : ℝ) / n)} = 1 / (n : ℝ) := by
  rw [measureReal_def, ex3H0_eq_restrict, Measure.restrict_apply
    (measurableSet_le continuous_norm.measurable measurable_const)]
  have hinter : {x : Fin n → ℝ | ‖x‖ ≤ (n : ℝ) ^ (-(1 : ℝ) / n)} ∩
      {x | ∀ i, x i ∈ Set.Icc 0 1} =
      {x | (∀ i, x i ∈ Set.Icc 0 1) ∧ ‖x‖ ≤ (n : ℝ) ^ (-(1 : ℝ) / n)} := by
    ext x; simp [and_comm]
  rw [hinter, volume_ex3Accept hn, ENNReal.toReal_ofReal (by positivity)]

/-- Missed-detection probability in Example 3: `1 - P_D = 1 / √n` for `3 ≤ n`. -/
theorem ex3PMiss_eq {n : ℕ} (hn : 3 ≤ n) :
    (ex3H1 n).real {x | ¬ ‖x‖ ≤ (n : ℝ) ^ (-(1 : ℝ) / n)} = 1 / Real.sqrt n := by
  have hm : MeasurableSet {x : Fin n → ℝ | ¬ ‖x‖ ≤ (n : ℝ) ^ (-(1 : ℝ) / n)} :=
    (measurableSet_le continuous_norm.measurable measurable_const).compl
  rw [measureReal_def, ex3H1_apply hn hm]
  have h1 : {x : Fin n → ℝ | (∀ i, x i ∈ Set.Icc 0 1) ∧ ‖x‖ ≤ (n : ℝ) ^ (-(1 : ℝ) / n)} ∩
      {x | ¬ ‖x‖ ≤ (n : ℝ) ^ (-(1 : ℝ) / n)} = ∅ := by ext x; simp
  have h2 : ({x : Fin n → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} \
      {x : Fin n → ℝ | (∀ i, x i ∈ Set.Icc 0 1) ∧ ‖x‖ ≤ (n : ℝ) ^ (-(1 : ℝ) / n)}) ∩
      {x | ¬ ‖x‖ ≤ (n : ℝ) ^ (-(1 : ℝ) / n)} =
      {x : Fin n → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} \
        {x : Fin n → ℝ | (∀ i, x i ∈ Set.Icc 0 1) ∧ ‖x‖ ≤ (n : ℝ) ^ (-(1 : ℝ) / n)} := by
    ext x; simp; tauto
  rw [h1, h2, measure_empty, mul_zero, zero_add, volume_ex3_cube_diff hn]
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hsub1 : 0 ≤ 1 - 1 / (n : ℝ) :=
    sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity))
  have hdiv : 0 ≤ Real.sqrt n / ((n : ℝ) - 1) := div_nonneg (Real.sqrt_nonneg _) (by linarith)
  rw [← ENNReal.ofReal_mul hdiv, ENNReal.toReal_ofReal (mul_nonneg hdiv hsub1)]
  have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt (by linarith)
  calc Real.sqrt n / ((n : ℝ) - 1) * (1 - 1 / (n : ℝ)) = Real.sqrt n / (n : ℝ) := by
        field_simp [show (n : ℝ) - 1 ≠ 0 by linarith]
    _ = Real.sqrt n / (Real.sqrt n ^ 2) := by rw [hsq]
    _ = 1 / Real.sqrt n := by field_simp

end Papers.arxiv_2408_06269
