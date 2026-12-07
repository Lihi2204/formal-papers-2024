module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Serra, Photios A. Stavrou, Marios
   Kountouris, "Alternating Minimization Schemes for Computing Rate-Distortion-Perception
   Functions With f -Divergence Perception Constraints", arXiv:2408.15015v2,
   https://arxiv.org/abs/2408.15015v1, DOI: https://doi.org/10.1109/tit.2025.3604602. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15015.Defs
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.Probability.Kernel.CondDistrib

import PaperLib.InformationTheory.Entropy.Conditional
import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Countable-Alphabet Conditional Entropy, Elias–Zipf Prefix Bound, and Coding Converse Helpers

Uses countable-alphabet `InformationTheory.shannonEntropy` and defines conditional entropy
`condEntropyCountableENN` in `ℝ≥0∞`, establishes the Elias–Zipf prefix weight upper bound on
conditional entropy (`condEntropyCountableENN_le_of_finite_fibers`), and proves the data-processing
converse (`mutualInfoRV_le_condEntropyCountableENN`) and coordinate superadditivity
(`sum_mutualInfoRV_le_of_pi`) for product sources.

## Main declarations
* `InformationTheory.shannonEntropy` (imported), `condEntropyCountableENN`,
  `shannonEntropy_eq_ofReal_sum_nat`, `shannonEntropy_le_log_card_nat`,
  `shannonEntropy_ne_top_of_finite_support`, `condEntropyCountableENN_const_left`.
* `eliasZipfWeight`, `tsum_eliasZipfWeight_eq_one`, `shannonEntropy_le_log_add_two_log_nat`,
  `integral_log_div_add_two_le`, `condEntropyCountableENN_le_of_finite_fibers`,
  `ae_finite_fiber_of_factor`.
* `mutualInfoRV_le_condEntropyCountableENN`, `toMeasure_pmf_pi`, `sum_mutualInfoRV_le_of_pi`.

## Source correspondence (`main.tex`)
* Section II-A (`lines 141–197`): operational coding-theorem analytical building blocks for
  `R_{cr}(D, P) = R(D, P)`. -/

public section
noncomputable section

namespace Papers.arxiv_2408_15015

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Countable-Alphabet Entropy and Conditional Entropy -/
section CountableEntropy

/-- Conditional entropy `H(K | U) = ∫⁻ u, H(condDistrib K U Prob u) ∂(Prob.map U)` in `ℝ≥0∞`. -/
def condEntropyCountableENN {Ω : Type*} [MeasurableSpace Ω] (K : Ω → ℕ) (U : Ω → ℝ)
    (Prob : Measure Ω) [IsFiniteMeasure Prob] : ℝ≥0∞ :=
  ∫⁻ u, shannonEntropy (condDistrib K U Prob u) ∂(Prob.map U)
/-- Definitional unfolding of `condEntropyCountableENN`. -/
theorem condEntropyCountableENN_def {Ω : Type*} [MeasurableSpace Ω] (K : Ω → ℕ) (U : Ω → ℝ)
    (Prob : Measure Ω) [IsFiniteMeasure Prob] :
    condEntropyCountableENN K U Prob =
      ∫⁻ u, shannonEntropy (condDistrib K U Prob u) ∂(Prob.map U) := by rfl
/-- The fiberwise countable entropy of `condDistrib K U Prob` is measurable. -/
theorem measurable_shannonEntropy_condDistrib {Ω : Type*} [MeasurableSpace Ω]
    (K : Ω → ℕ) (U : Ω → ℝ) (Prob : Measure Ω) [IsFiniteMeasure Prob] :
    Measurable fun u ↦ shannonEntropy (condDistrib K U Prob u) := by
  simp_rw [shannonEntropy_def]
  exact Measurable.tsum fun k ↦ ENNReal.measurable_ofReal.comp
    (Real.continuous_negMulLog.measurable.comp
      (Kernel.measurable_coe (condDistrib K U Prob) (measurableSet_singleton k)).ennreal_toReal)
/-- Conditional entropy of a constant `ℕ`-valued random variable given `U` vanishes. -/
@[simp] theorem condEntropyCountableENN_const_left {Ω : Type*} [MeasurableSpace Ω]
    (c : ℕ) {U : Ω → ℝ} (Prob : Measure Ω) [IsFiniteMeasure Prob] (hU : Measurable U) :
    condEntropyCountableENN (fun _ : Ω ↦ c) U Prob = 0 := by
  rw [condEntropyCountableENN_def]
  have hae : (fun u ↦ shannonEntropy (condDistrib (fun _ ↦ c) U Prob u)) =ᵐ[Prob.map U] 0 := by
    filter_upwards [condDistrib_const hU.aemeasurable c] with u hu
    rw [hu, Kernel.deterministic_apply, shannonEntropy_dirac]; rfl
  exact lintegral_eq_zero_of_ae_eq_zero hae
private lemma sum_measureReal_singleton_eq_one_of_compl_null {μ : Measure ℕ}
    [IsProbabilityMeasure μ] {s : Finset ℕ} (hs : μ (s : Set ℕ)ᶜ = 0) :
    ∑ k ∈ s, μ.real {k} = 1 := by
  have hs_full : μ (s : Set ℕ) = 1 := by
    have hadd := measure_add_measure_compl (μ := μ) s.measurableSet
    rwa [hs, add_zero, measure_univ] at hadd
  have hsum : ∑ k ∈ s, μ {k} = μ (s : Set ℕ) := by
    rw [← measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun _ _ ↦ measurableSet_singleton _)]
    congr 1; ext k; simp
  rw [show (∑ k ∈ s, μ.real {k}) = (∑ k ∈ s, μ {k}).toReal from by
    rw [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _]; rfl, hsum, hs_full, ENNReal.toReal_one]
/-- Finitely supported probability measures on `ℕ` have Shannon entropy given by a finite sum. -/
theorem shannonEntropy_eq_ofReal_sum_nat {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {s : Finset ℕ} (hs : μ (s : Set ℕ)ᶜ = 0) :
    shannonEntropy μ = ENNReal.ofReal (∑ k ∈ s, Real.negMulLog (μ.real {k})) := by
  rw [shannonEntropy_def, tsum_eq_sum (s := s)]
  · symm; refine ENNReal.ofReal_sum_of_nonneg fun k _ ↦ Real.negMulLog_nonneg measureReal_nonneg ?_
    rw [Measure.real]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  · intro k hk
    simp [Measure.real, measure_mono_null (Set.singleton_subset_iff.mpr (by simpa using hk)) hs]
/-- Finitely supported probability measures on `ℕ` have entropy bounded by `log s.card`. -/
theorem shannonEntropy_le_log_card_nat {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {s : Finset ℕ} (hs : μ (s : Set ℕ)ᶜ = 0) :
    shannonEntropy μ ≤ ENNReal.ofReal (Real.log (s.card : ℝ)) := by
  rw [shannonEntropy_eq_ofReal_sum_nat hs]; refine ENNReal.ofReal_le_ofReal ?_
  by_cases hne : s.Nonempty
  · have hc_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
    have hpt : ∀ k ∈ s, Real.negMulLog (μ.real {k}) - μ.real {k} * Real.log (s.card : ℝ) ≤
        (s.card : ℝ)⁻¹ - μ.real {k} := fun k _ ↦ by
      by_cases hp0 : μ.real {k} = 0
      · simp [hp0]
      · have hp_pos : 0 < μ.real {k} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hp0)
        have hlog := Real.log_le_sub_one_of_pos (div_pos (inv_pos.mpr hc_pos) hp_pos)
        rw [Real.log_div (inv_ne_zero hc_pos.ne') hp0, Real.log_inv] at hlog
        have hm := mul_le_mul_of_nonneg_left hlog hp_pos.le
        rw [mul_sub, mul_sub, mul_one, mul_comm (μ.real {k}) ((s.card : ℝ)⁻¹ / μ.real {k}),
          div_mul_cancel₀ _ hp0] at hm
        rw [Real.negMulLog]; linarith
    have hsum := Finset.sum_le_sum hpt
    simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul,
      sum_measureReal_singleton_eq_one_of_compl_null hs, one_mul,
      mul_inv_cancel₀ hc_pos.ne', sub_self] at hsum; linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
    have h0 : (1 : ℝ) = 0 := by simpa using (sum_measureReal_singleton_eq_one_of_compl_null hs).symm
    norm_num at h0
/-- Finitely supported probability measures on `ℕ` have finite `shannonEntropy`. -/
theorem shannonEntropy_ne_top_of_finite_support {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {s : Finset ℕ} (hs : μ (s : Set ℕ)ᶜ = 0) : shannonEntropy μ ≠ ⊤ := by
  rw [shannonEntropy_eq_ofReal_sum_nat hs]; exact ENNReal.ofReal_ne_top
end CountableEntropy

/-! ### 2. Elias–Zipf Prefix Weight Entropy Upper Bound -/
section EliasZipf

/-- Elias–Zipf prefix probability weight `((2 ^ ⌊log₂ k⌋) * (⌊log₂ k⌋ + 1) * (⌊log₂ k⌋ + 2))⁻¹`
for `k ≥ 1`, vanishing at `0`. -/
def eliasZipfWeight (k : ℕ) : ℝ :=
  if k = 0 then 0
  else ((2 : ℝ) ^ (Nat.log 2 k) * ((Nat.log 2 k + 1 : ℕ) : ℝ) *
    ((Nat.log 2 k + 2 : ℕ) : ℝ))⁻¹
/-- Definitional unfolding of `eliasZipfWeight`. -/
theorem eliasZipfWeight_def (k : ℕ) :
    eliasZipfWeight k = if k = 0 then 0 else ((2 : ℝ) ^ (Nat.log 2 k) *
      ((Nat.log 2 k + 1 : ℕ) : ℝ) * ((Nat.log 2 k + 2 : ℕ) : ℝ))⁻¹ := by rfl
/-- `eliasZipfWeight 0 = 0`. -/
@[simp, grind =] theorem eliasZipfWeight_zero : eliasZipfWeight 0 = 0 := by
  simp [eliasZipfWeight_def]
/-- `eliasZipfWeight k` is strictly positive for all `k ≥ 1`. -/
theorem eliasZipfWeight_pos {k : ℕ} (hk : 1 ≤ k) : 0 < eliasZipfWeight k := by
  rw [eliasZipfWeight_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]; positivity
/-- `eliasZipfWeight k` is nonnegative for all `k : ℕ`. -/
theorem eliasZipfWeight_nonneg (k : ℕ) : 0 ≤ eliasZipfWeight k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk; exacts [by simp, (eliasZipfWeight_pos hk).le]
private lemma sum_Ico_pow_two_eliasZipfWeight (L : ℕ) :
    ∑ k ∈ Finset.Ico (2 ^ L) (2 ^ (L + 1)), eliasZipfWeight k =
      ((L : ℝ) + 1)⁻¹ - ((L : ℝ) + 2)⁻¹ := by
  have hterm : ∀ k ∈ Finset.Ico (2 ^ L) (2 ^ (L + 1)),
      eliasZipfWeight k = ((2 : ℝ) ^ L * ((L : ℝ) + 1) * ((L : ℝ) + 2))⁻¹ := fun k hk ↦ by
    rw [Finset.mem_Ico] at hk
    have hk_pos : k ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by positivity) hk.1)
    have hlog : Nat.log 2 k = L := (Nat.log_eq_iff (Or.inr ⟨by norm_num, hk_pos⟩)).mpr ⟨hk.1, hk.2⟩
    rw [eliasZipfWeight_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hk_pos), hlog]; push_cast; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico,
    show 2 ^ (L + 1) - 2 ^ L = 2 ^ L by rw [pow_succ]; omega, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  have : (L : ℝ) + 1 ≠ 0 := by positivity
  have : (L : ℝ) + 2 ≠ 0 := by positivity
  have : (2 : ℝ) ^ L ≠ 0 := by positivity
  field_simp; ring
private lemma sum_range_pow_two_eliasZipfWeight (N : ℕ) :
    ∑ k ∈ Finset.range (2 ^ N), eliasZipfWeight k = 1 - ((N : ℝ) + 1)⁻¹ := by
  induction N with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.range (2 ^ (m + 1)) =
        Finset.range (2 ^ m) ∪ Finset.Ico (2 ^ m) (2 ^ (m + 1)) := by
      ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      have hpow : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m); omega
    have hdisj : Disjoint (Finset.range (2 ^ m)) (Finset.Ico (2 ^ m) (2 ^ (m + 1))) :=
      Finset.disjoint_left.mpr fun k h1 h2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj, ih, sum_Ico_pow_two_eliasZipfWeight m]; push_cast; ring
/-- `eliasZipfWeight` is summable on `ℕ`. -/
theorem summable_eliasZipfWeight : Summable eliasZipfWeight := by
  refine summable_of_sum_le (c := (1 : ℝ)) eliasZipfWeight_nonneg fun s ↦ ?_
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ k ∈ s, k < 2 ^ N := by
    by_cases hs : s.Nonempty
    · exact ⟨s.max' hs + 1, fun k hk ↦ lt_of_le_of_lt (s.le_max' k hk)
        (lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_lt Nat.lt_two_pow_self))⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs; exact ⟨0, fun _ h ↦ by simp at h⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_range.mpr (hN k hk))
    fun _ _ _ ↦ eliasZipfWeight_nonneg _).trans ?_
  rw [sum_range_pow_two_eliasZipfWeight]; linarith [inv_pos.mpr (by positivity : (0 : ℝ) < N + 1)]
/-- **Elias–Zipf partition of unity**: `∑' k : ℕ, eliasZipfWeight k = 1`. -/
theorem tsum_eliasZipfWeight_eq_one : ∑' k : ℕ, eliasZipfWeight k = 1 := by
  have hlim_sum := summable_eliasZipfWeight.hasSum.tendsto_sum_nat.comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2))
  have hlim_val : Tendsto (fun N : ℕ ↦ 1 - ((N : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
  exact tendsto_nhds_unique hlim_sum
    (hlim_val.congr fun N ↦ (sum_range_pow_two_eliasZipfWeight N).symm)
private lemma neg_log_eliasZipfWeight_le {k : ℕ} (hk : 1 ≤ k) :
    -Real.log (eliasZipfWeight k) ≤
      Real.log (k : ℝ) + 2 * Real.log (Real.log (k : ℝ) / Real.log 2 + 2) := by
  set L := Nat.log 2 k
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h2L_le : (2 : ℝ) ^ L ≤ (k : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt hk)
  have hL_le_log : (L : ℝ) ≤ Real.log (k : ℝ) / Real.log 2 := by
    have hlog := Real.log_le_log (by positivity) h2L_le; rw [Real.log_pow] at hlog
    exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr hlog
  rw [eliasZipfWeight_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.ne_of_gt hk)),
    Real.log_inv, neg_neg, show (2 : ℝ) ^ L * ((L + 1 : ℕ) : ℝ) * ((L + 2 : ℕ) : ℝ) =
      (2 : ℝ) ^ L * (((L : ℝ) + 1) * ((L : ℝ) + 2)) by push_cast; ring,
    Real.log_mul (by positivity) (by positivity)]
  have hlog2L := Real.log_le_log (by positivity) h2L_le
  have hlogL12 : Real.log (((L : ℝ) + 1) * ((L : ℝ) + 2)) ≤ 2 * Real.log ((L : ℝ) + 2) := by
    have hl := Real.log_le_log (by positivity)
      (show ((L : ℝ) + 1) * ((L : ℝ) + 2) ≤ ((L : ℝ) + 2) ^ 2 by nlinarith)
    rwa [Real.log_pow, Nat.cast_ofNat] at hl
  have hlog_arg := Real.log_le_log (by positivity : (0 : ℝ) < (L : ℝ) + 2)
    (show (L : ℝ) + 2 ≤ Real.log (k : ℝ) / Real.log 2 + 2 by linarith)
  linarith
/-- **Elias–Zipf entropy upper bound** on a finitely supported probability measure on `ℕ \ {0}`. -/
theorem shannonEntropy_le_log_add_two_log_nat {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {s : Finset ℕ} (hs : μ (s : Set ℕ)ᶜ = 0) (hs0 : 0 ∉ s) :
    let E := ∑ k ∈ s, μ.real {k} * Real.log (k : ℝ)
    shannonEntropy μ ≤ ENNReal.ofReal (E + 2 * Real.log (E / Real.log 2 + 2)) := by
  intro E; rw [shannonEntropy_eq_ofReal_sum_nat hs]; refine ENNReal.ofReal_le_ofReal ?_
  have hsum_p := sum_measureReal_singleton_eq_one_of_compl_null hs
  have hsum_w : ∑ k ∈ s, eliasZipfWeight k ≤ 1 :=
    (summable_eliasZipfWeight.sum_le_tsum s fun _ _ ↦ eliasZipfWeight_nonneg _).trans_eq
      tsum_eliasZipfWeight_eq_one
  have hgibbs : ∑ k ∈ s, Real.negMulLog (μ.real {k}) ≤
      ∑ k ∈ s, μ.real {k} * (-Real.log (eliasZipfWeight k)) := by
    have hs1 : ∑ k ∈ s, (Real.negMulLog (μ.real {k}) - μ.real {k} *
        (-Real.log (eliasZipfWeight k))) ≤ ∑ k ∈ s, (eliasZipfWeight k - μ.real {k}) :=
      Finset.sum_le_sum fun k hk ↦ by
        have hw_pos : 0 < eliasZipfWeight k :=
          eliasZipfWeight_pos (Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hs0 (h0 ▸ hk))
        by_cases hp0 : μ.real {k} = 0
        · simp [hp0, hw_pos.le]
        · have hp_pos : 0 < μ.real {k} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hp0)
          have hlog := Real.log_le_sub_one_of_pos (div_pos hw_pos hp_pos)
          rw [Real.log_div hw_pos.ne' hp0] at hlog
          have hm := mul_le_mul_of_nonneg_left hlog hp_pos.le
          rw [mul_sub, mul_sub, mul_one, mul_comm (μ.real {k}) (eliasZipfWeight k / μ.real {k}),
            div_mul_cancel₀ _ hp0] at hm
          rw [Real.negMulLog]; linarith
    simp only [Finset.sum_sub_distrib] at hs1; linarith
  have hE_nn : 0 ≤ E := Finset.sum_nonneg fun k hk ↦ mul_nonneg measureReal_nonneg
    (Real.log_nonneg (Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hs0 (h0 ▸ hk))))
  have hy0_pos : 0 < E / Real.log 2 + 2 := by
    have := div_nonneg hE_nn (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le; linarith
  have hbound : ∑ k ∈ s, μ.real {k} * (-Real.log (eliasZipfWeight k)) ≤
      E + 2 * ∑ k ∈ s, μ.real {k} * Real.log (Real.log (k : ℝ) / Real.log 2 + 2) := by
    have hs2 := Finset.sum_le_sum fun k hk ↦ by
      have h1 := mul_le_mul_of_nonneg_left (neg_log_eliasZipfWeight_le
        (Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hs0 (h0 ▸ hk)))
        (measureReal_nonneg (μ := μ) (s := {k}))
      rw [mul_add] at h1
      exact show μ.real {k} * (-Real.log (eliasZipfWeight k)) ≤ μ.real {k} * Real.log (k : ℝ) +
        2 * (μ.real {k} * Real.log (Real.log (k : ℝ) / Real.log 2 + 2)) by linarith
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs2; exact hs2
  have hjensen : ∑ k ∈ s, μ.real {k} * Real.log (Real.log (k : ℝ) / Real.log 2 + 2) ≤
      Real.log (E / Real.log 2 + 2) := by
    set y0 := E / Real.log 2 + 2
    have hs3 := Finset.sum_le_sum fun k hk ↦ by
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hs0 (h0 ▸ hk)
      have hyk_pos : 0 < Real.log (k : ℝ) / Real.log 2 + 2 := by
        have := div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hk1))
          (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le; linarith
      have htan := Real.log_le_sub_one_of_pos (div_pos hyk_pos hy0_pos)
      rw [Real.log_div hyk_pos.ne' hy0_pos.ne'] at htan
      have hm := mul_le_mul_of_nonneg_left htan (measureReal_nonneg (μ := μ) (s := {k}))
      rw [mul_sub, mul_sub, mul_one, ← mul_div_assoc] at hm
      exact show μ.real {k} * Real.log (Real.log (k : ℝ) / Real.log 2 + 2) ≤ μ.real {k} *
        Real.log y0 + (μ.real {k} * (Real.log (k : ℝ) / Real.log 2 + 2)) / y0 - μ.real {k} by
          linarith
    have hsum_y : ∑ k ∈ s, μ.real {k} * (Real.log (k : ℝ) / Real.log 2 + 2) = y0 := by
      simp_rw [mul_add, ← mul_div_assoc]
      rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, hsum_p, one_mul]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.sum_div, hsum_p, hsum_y, one_mul, div_self hy0_pos.ne', add_sub_cancel_right] at hs3
    exact hs3
  linarith
/-- Integral Jensen inequality for `x ↦ Real.log (x / Real.log 2 + 2)` on a probability space. -/
theorem integral_log_div_add_two_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {g : α → ℝ} (hg : Integrable g ν) (hgnn : ∀ᵐ a ∂ν, 0 ≤ g a) :
    Integrable (fun a ↦ Real.log (g a / Real.log 2 + 2)) ν ∧
      ∫ a, Real.log (g a / Real.log 2 + 2) ∂ν ≤ Real.log ((∫ a, g a ∂ν) / Real.log 2 + 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hE_nn : 0 ≤ ∫ a, g a ∂ν := integral_nonneg_of_ae hgnn
  set y0 := (∫ a, g a ∂ν) / Real.log 2 + 2
  have hy0_pos : 0 < y0 := by positivity
  have hm : AEStronglyMeasurable (fun a ↦ Real.log (g a / Real.log 2 + 2)) ν :=
    (Real.measurable_log.comp_aemeasurable
      ((hg.aemeasurable.div_const _).add_const _)).aestronglyMeasurable
  have hsum_int : Integrable (fun a ↦ g a / Real.log 2 + 2) ν :=
    ((hg.div_const (Real.log 2)).add (integrable_const (2 : ℝ))).congr
      (Eventually.of_forall fun _ ↦ rfl)
  have hint : Integrable (fun a ↦ Real.log (g a / Real.log 2 + 2)) ν := by
    refine hsum_int.mono' hm ?_
    filter_upwards [hgnn] with a ha
    have hga : 1 ≤ g a / Real.log 2 + 2 := by have := div_nonneg ha hlog2.le; linarith
    rw [Real.norm_of_nonneg (Real.log_nonneg hga)]
    linarith [Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hga)]
  refine ⟨hint, ?_⟩
  have hi_div : Integrable (fun a ↦ (g a / Real.log 2 + 2) / y0) ν := hsum_int.div_const y0
  have h12 : Integrable (fun a ↦ Real.log y0 + (g a / Real.log 2 + 2) / y0) ν :=
    ((integrable_const (Real.log y0)).add hi_div).congr (Eventually.of_forall fun _ ↦ rfl)
  have hrhs_int : Integrable (fun a ↦ Real.log y0 + (g a / Real.log 2 + 2) / y0 - 1) ν :=
    (h12.sub (integrable_const (1 : ℝ))).congr (Eventually.of_forall fun _ ↦ rfl)
  have hint_mono := integral_mono_ae hint hrhs_int (by
    filter_upwards [hgnn] with a ha
    have hy_pos : 0 < g a / Real.log 2 + 2 := by have := div_nonneg ha hlog2.le; linarith
    have htan := Real.log_le_sub_one_of_pos (div_pos hy_pos hy0_pos)
    rw [Real.log_div hy_pos.ne' hy0_pos.ne'] at htan; linarith)
  have hdiv_eq : ∫ a, (g a / Real.log 2 + 2) / y0 ∂ν = 1 := by
    rw [integral_div, integral_add (hg.div_const _) (integrable_const _), integral_div,
      integral_const, smul_eq_mul, probReal_univ, one_mul]; exact div_self hy0_pos.ne'
  have hrhs_eq : ∫ a, (Real.log y0 + (g a / Real.log 2 + 2) / y0 - 1) ∂ν = Real.log y0 := by
    rw [integral_sub h12 (integrable_const _),
      integral_add (integrable_const _) hi_div, integral_const, integral_const,
      smul_eq_mul, smul_eq_mul, probReal_univ, one_mul, one_mul, hdiv_eq]; ring
  exact hint_mono.trans_eq hrhs_eq
private lemma integral_eq_sum_of_compl_null {μ : Measure ℕ} [IsFiniteMeasure μ]
    {s : Finset ℕ} (hs : μ (s : Set ℕ)ᶜ = 0) (f : ℕ → ℝ) :
    ∫ k : ℕ, f k ∂μ = ∑ k ∈ s, μ.real {k} * f k := by
  classical
  have h_ae : f =ᵐ[μ] fun k ↦ ∑ j ∈ s, ({j} : Set ℕ).indicator f k := by
    filter_upwards [ae_iff.mpr (measure_mono_null (fun k hk ↦ hk) hs)] with k hk
    have hmem : k ∈ s := by simpa using hk
    rw [Finset.sum_eq_single k (fun j _ hj ↦ Set.indicator_of_notMem (by simp [hj.symm]) _)
      (fun h ↦ absurd hmem h), Set.indicator_of_mem rfl]
  rw [integral_congr_ae h_ae, integral_finsetSum s fun j _ ↦
    (integrable_indicator_iff (measurableSet_singleton j)).mpr integrableOn_singleton]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [integral_indicator (measurableSet_singleton j), Measure.restrict_singleton,
      integral_smul_measure, integral_dirac, smul_eq_mul, Measure.real]
/-- **Conditional Elias–Zipf entropy bound** when a.e. conditional fiber of `K` given `U` is
finitely supported on `ℕ \ {0}`. -/
theorem condEntropyCountableENN_le_of_finite_fibers {Ω : Type*} [MeasurableSpace Ω]
    (K : Ω → ℕ) (U : Ω → ℝ) (Prob : Measure Ω) [IsProbabilityMeasure Prob]
    (hK : Measurable K) (hU : Measurable U)
    (hInt : Integrable (fun ω ↦ Real.log (K ω : ℝ)) Prob)
    (hfiber : ∀ᵐ u ∂(Prob.map U),
      ∃ s : Finset ℕ, 0 ∉ s ∧ condDistrib K U Prob u (s : Set ℕ)ᶜ = 0) :
    let E_log := ∫ ω, Real.log (K ω : ℝ) ∂Prob
    condEntropyCountableENN K U Prob ≤
      ENNReal.ofReal (E_log + 2 * Real.log (E_log / Real.log 2 + 2)) := by
  intro E_log
  have : IsProbabilityMeasure (Prob.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).mpr inferInstance
  let f : ℝ × ℕ → ℝ := fun p ↦ Real.log (p.2 : ℝ)
  have hf_meas : StronglyMeasurable f :=
    (Real.measurable_log.comp ((measurable_of_countable _).comp measurable_snd)).stronglyMeasurable
  have hf_int_map : Integrable f (Prob.map fun ω ↦ (U ω, K ω)) := by
    rw [integrable_map_measure hf_meas.aestronglyMeasurable (hU.prodMk hK).aemeasurable]; exact hInt
  let g : ℝ → ℝ := fun u ↦ ∫ k : ℕ, Real.log (k : ℝ) ∂(condDistrib K U Prob u)
  have hg_int : Integrable g (Prob.map U) :=
    hf_int_map.integral_condDistrib_map hU.aemeasurable hK.aemeasurable
  have hE_eq : ∫ u, g u ∂(Prob.map U) = E_log := by
    have hcomp := Measure.integral_compProd (μ := Prob.map U) (κ := condDistrib K U Prob)
      (by rwa [compProd_map_condDistrib hU.aemeasurable hK.aemeasurable])
    change ∫ p, f p ∂((Prob.map U) ⊗ₘ condDistrib K U Prob) = _ at hcomp
    rw [compProd_map_condDistrib hU.aemeasurable hK.aemeasurable,
      integral_map (hU.prodMk hK).aemeasurable hf_meas.aestronglyMeasurable] at hcomp
    exact hcomp.symm
  have hfib_prop : ∀ᵐ u ∂(Prob.map U), 0 ≤ g u ∧
      shannonEntropy (condDistrib K U Prob u) ≤
        ENNReal.ofReal (g u + 2 * Real.log (g u / Real.log 2 + 2)) := by
    filter_upwards [hfiber] with u ⟨s, hs0, hs⟩
    have hg_eq : g u = ∑ k ∈ s, (condDistrib K U Prob u).real {k} * Real.log (k : ℝ) :=
      integral_eq_sum_of_compl_null hs fun k ↦ Real.log (k : ℝ)
    have hgnn : 0 ≤ g u := by
      rw [hg_eq]; exact Finset.sum_nonneg fun k hk ↦ mul_nonneg measureReal_nonneg
        (Real.log_nonneg (Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hs0 (h0 ▸ hk))))
    refine ⟨hgnn, ?_⟩; have hb := shannonEntropy_le_log_add_two_log_nat hs hs0
    dsimp only at hb; rwa [← hg_eq] at hb
  have hg_nn : ∀ᵐ u ∂(Prob.map U), 0 ≤ g u := hfib_prop.mono fun _ h ↦ h.1
  obtain ⟨hlog_int, hlog_le⟩ := integral_log_div_add_two_le hg_int hg_nn
  rw [hE_eq] at hlog_le
  let H : ℝ → ℝ := fun u ↦ g u + 2 * Real.log (g u / Real.log 2 + 2)
  have hH_int : Integrable H (Prob.map U) := hg_int.add (hlog_int.const_mul 2)
  have hH_nn : ∀ᵐ u ∂(Prob.map U), 0 ≤ H u := by
    filter_upwards [hg_nn] with u hu
    have hln : 0 ≤ Real.log (g u / Real.log 2 + 2) := Real.log_nonneg
      (by have := div_nonneg hu (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le; linarith)
    dsimp [H]; linarith
  calc condEntropyCountableENN K U Prob
    _ ≤ ∫⁻ u, ENNReal.ofReal (H u) ∂(Prob.map U) := lintegral_mono_ae (hfib_prop.mono fun _ h ↦ h.2)
    _ = ENNReal.ofReal (∫ u, H u ∂(Prob.map U)) :=
        (ofReal_integral_eq_lintegral_ofReal hH_int hH_nn).symm
    _ ≤ ENNReal.ofReal (E_log + 2 * Real.log (E_log / Real.log 2 + 2)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp [H]; rw [integral_add hg_int (hlog_int.const_mul 2), integral_const_mul, hE_eq]
        linarith
/-- Finite-alphabet factor codes produce finitely supported conditional fibers on `ℕ \ {0}`. -/
theorem ae_finite_fiber_of_factor {Ω α : Type*} [MeasurableSpace Ω] [Finite α]
    [MeasurableSpace α] (Z : Ω → α) (U : Ω → ℝ) (Prob : Measure Ω) [IsFiniteMeasure Prob]
    (f : α × ℝ → ℕ) (hf : Measurable f) (hfpos : ∀ a u, 1 ≤ f (a, u))
    (hZ : Measurable Z) (hU : Measurable U) :
    ∀ᵐ u ∂(Prob.map U), ∃ s : Finset ℕ, 0 ∉ s ∧
      condDistrib (fun ω ↦ f (Z ω, U ω)) U Prob u (s : Set ℕ)ᶜ = 0 := by
  let _ : Fintype α := Fintype.ofFinite α
  let K : Ω → ℕ := fun ω ↦ f (Z ω, U ω)
  have hK : Measurable K := hf.comp (hZ.prodMk hU)
  let s : ℝ → Finset ℕ := fun u ↦ (Finset.univ : Finset α).image fun a ↦ f (a, u)
  let E : Set (ℝ × ℕ) := {p | p.2 ∉ (s p.1 : Set ℕ)}
  have hE_meas : MeasurableSet E := by
    rw [show E = ⋂ a : α, {p : ℝ × ℕ | p.2 ≠ f (a, p.1)} by ext ⟨u, k⟩; simp [E, s, eq_comm]]
    exact MeasurableSet.iInter fun a ↦ (measurableSet_eq_fun measurable_snd
      (hf.comp (measurable_const.prodMk measurable_fst))).compl
  have hcomp0 : ((Prob.map U) ⊗ₘ condDistrib K U Prob) E = 0 := by
    rw [compProd_map_condDistrib hU.aemeasurable hK.aemeasurable,
      Measure.map_apply (hU.prodMk hK) hE_meas,
      show (fun ω ↦ (U ω, K ω)) ⁻¹' E = ∅ by ext ω; simp [E, s, K], measure_empty]
  rw [Measure.compProd_apply hE_meas, lintegral_eq_zero_iff
    (Kernel.measurable_kernel_prodMk_left hE_meas)] at hcomp0
  filter_upwards [hcomp0] with u hu
  refine ⟨s u, ?_, hu⟩
  simp only [s, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  intro a ha; have := hfpos a u; omega
end EliasZipf

/-! ### 3. Converse Building Blocks: Data Processing and Product Superadditivity -/
section ConverseHelpers

private lemma klDiv_factor_eq_shannonEntropy {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (ν_X : Measure X) [IsProbabilityMeasure ν_X] (g : X → ℕ) :
    klDiv (ν_X.map fun x ↦ (x, g x)) (ν_X.prod (ν_X.map g)) =
      shannonEntropy (ν_X.map g) := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  set ξ := ν_X.map fun x ↦ (x, g x); set κ := ν_X.map g; set η := ν_X.prod κ
  have : IsProbabilityMeasure ξ :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure κ :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  have hle_κ : ∀ x : X, ν_X {x} ≤ κ {g x} := fun x ↦ by
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
    exact measure_mono fun y hy ↦ by
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hy ⊢; rw [hy]
  have hξ_sing : ∀ x k, ξ {(x, k)} = if k = g x then ν_X {x} else 0 := fun x k ↦ by
    dsimp only [ξ]; rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
    split_ifs with hk
    · subst hk; congr 1; ext y
      exact ⟨fun h ↦ (Prod.ext_iff.mp h).1, fun h ↦ Prod.ext h (congrArg g h)⟩
    · have hpre : (fun x' ↦ (x', g x')) ⁻¹' {(x, k)} = ∅ := by
        ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.ext_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hy hgy; exact hk (hgy.symm.trans (congrArg g hy))
      rw [hpre, measure_empty]
  have hac : ξ ≪ η := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    rw [← lintegral_indicator_one MeasurableSet.of_discrete,
      lintegral_map (measurable_one.indicator MeasurableSet.of_discrete) Measurable.of_discrete,
      lintegral_fintype]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hmem : (x, g x) ∈ s
    · have hη0 : η {(x, g x)} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr hmem) hs
      rw [← Set.singleton_prod_singleton, Measure.prod_prod, mul_eq_zero] at hη0
      have hν0 : ν_X {x} = 0 :=
        hη0.elim id fun hκ0 ↦ le_antisymm ((hle_κ x).trans_eq hκ0) bot_le
      simp [hν0]
    · simp [Set.indicator_of_notMem hmem]
  have hllr_int : Integrable (llr ξ η) ξ := by
    rw [integrable_map_measure (Measurable.of_discrete (α := X × ℕ) (β := ℝ)).aestronglyMeasurable
      Measurable.of_discrete.aemeasurable]; exact Integrable.of_finite
  have hkl_ne_top : klDiv ξ η ≠ ⊤ := klDiv_ne_top hac hllr_int
  have hkl_toReal : (klDiv ξ η).toReal = ∑ k ∈ (Finset.univ : Finset X).image g,
      Real.negMulLog (κ.real {k}) := by
    rw [toReal_klDiv_of_measure_eq hac (by simp), integral_map Measurable.of_discrete.aemeasurable
      (Measurable.of_discrete (α := X × ℕ) (β := ℝ)).aestronglyMeasurable,
      integral_fintype Integrable.of_finite]
    have hterm : ∀ x : X, ν_X.real {x} • llr ξ η (x, g x) =
        ν_X.real {x} * (-Real.log (κ.real {g x})) := fun x ↦ by
      rw [smul_eq_mul]; by_cases hν0 : ν_X {x} = 0
      · simp [Measure.real, hν0]
      · have hκ0 : κ {g x} ≠ 0 := fun h0 ↦ hν0 (le_antisymm ((hle_κ x).trans_eq h0) bot_le)
        have hη0 : η {(x, g x)} ≠ 0 := by
          rw [← Set.singleton_prod_singleton, Measure.prod_prod]; exact mul_ne_zero hν0 hκ0
        rw [Measure.llr_eq_log_real_div_real_singleton ξ η (x, g x) hη0 (measure_ne_top _ _)]
        simp_rw [Measure.real]
        rw [hξ_sing, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
          show (η {(x, g x)}).toReal = (ν_X {x}).toReal * (κ {g x}).toReal by
            rw [← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul]]
        have hνr_pos : 0 < (ν_X {x}).toReal := ENNReal.toReal_pos hν0 (measure_ne_top _ _)
        rw [div_mul_eq_div_div, div_self hνr_pos.ne', one_div, Real.log_inv]
    simp_rw [hterm]
    rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset X))
      (t := (Finset.univ : Finset X).image g)
      (fun x _ ↦ Finset.mem_image_of_mem g (Finset.mem_univ x))
      (fun x ↦ ν_X.real {x} * (-Real.log (κ.real {g x})))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsum_k : (∑ x ∈ Finset.univ with g x = k, ν_X.real {x} * (-Real.log (κ.real {g x}))) =
        (∑ x ∈ Finset.univ with g x = k, ν_X.real {x}) * (-Real.log (κ.real {k})) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
    have hκ_eq : ∑ x ∈ Finset.univ with g x = k, ν_X.real {x} = κ.real {k} := by
      have hκ_m : κ {k} = ∑ x ∈ Finset.univ with g x = k, ν_X {x} := by
        rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
          show g ⁻¹' {k} = ↑(Finset.univ.filter fun x ↦ g x = k) by ext x; simp,
          ← sum_measure_singleton]
      rw [Measure.real, hκ_m, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]; rfl
    rw [hsum_k, hκ_eq, Real.negMulLog]; ring
  have hκ_supp : κ (((Finset.univ : Finset X).image g : Finset ℕ) : Set ℕ)ᶜ = 0 := by
    rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.compl (Finset.measurableSet _)),
      show g ⁻¹' (((Finset.univ : Finset X).image g : Finset ℕ) : Set ℕ)ᶜ = ∅ by ext x; simp,
      measure_empty]
  rw [← ENNReal.ofReal_toReal hkl_ne_top, hkl_toReal, shannonEntropy_eq_ofReal_sum_nat hκ_supp]
/-- **Data-processing + disintegration converse**: any randomized encoder `f_E(X, U)` and decoder
`g_D(K, U)` with `X ⟂ᵢ[Prob] U` satisfies `I(X; Y) ≤ H(K | U)`. -/
theorem mutualInfoRV_le_condEntropyCountableENN {Ω : Type*} [MeasurableSpace Ω]
    {X : Type*} [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (Prob : Measure Ω) [IsProbabilityMeasure Prob]
    {U : Ω → ℝ} (hU : Measurable U) {X_v : Ω → X} (hX : Measurable X_v)
    {f_E : X × ℝ → ℕ} (hf : Measurable f_E) {g_D : ℕ × ℝ → X} (hg : Measurable g_D)
    (hIndep : X_v ⟂ᵢ[Prob] U) :
    mutualInfoRV X_v (fun ω ↦ g_D (f_E (X_v ω, U ω), U ω)) Prob ≤
      condEntropyCountableENN (fun ω ↦ f_E (X_v ω, U ω)) U Prob := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let K : Ω → ℕ := fun ω ↦ f_E (X_v ω, U ω)
  have hK : Measurable K := hf.comp (hX.prodMk hU)
  have hdpi : mutualInfoRV X_v (fun ω ↦ g_D (K ω, U ω)) Prob ≤
      mutualInfoRV X_v (fun ω ↦ (K ω, U ω)) Prob := by
    change mutualInfoRV (id ∘ X_v) (g_D ∘ fun ω ↦ (K ω, U ω)) Prob ≤ _
    exact mutualInfoRV_comp_le hX.aemeasurable (hK.prodMk hU).aemeasurable measurable_id hg
  refine hdpi.trans ?_
  let μ_U := Prob.map U; let ν_X := Prob.map X_v
  have : IsProbabilityMeasure μ_U :=
    (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure ν_X :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  let e : X × (ℕ × ℝ) ≃ᵐ ℝ × (X × ℕ) :=
    ⟨⟨fun p ↦ (p.2.2, (p.1, p.2.1)), fun q ↦ (q.2.1, (q.2.2, q.1)),
      fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩,
     measurable_snd.snd.prodMk (measurable_fst.prodMk measurable_snd.fst),
     measurable_snd.fst.prodMk (measurable_snd.snd.prodMk measurable_fst)⟩
  let ρ₀ := Prob.map fun ω ↦ (X_v ω, (K ω, U ω))
  let σ₀ := ν_X.prod (Prob.map fun ω ↦ (K ω, U ω))
  have hmi_eq : mutualInfoRV X_v (fun ω ↦ (K ω, U ω)) Prob = klDiv (ρ₀.map e) (σ₀.map e) := by
    rw [mutualInfoRV_def, mutualInfo_def, Measure.fst_map_prodMk hX (hK.prodMk hU),
      Measure.snd_map_prodMk hX (hK.prodMk hU)]
    refine le_antisymm ?_ (klDiv_map_le ρ₀ σ₀ e.measurable)
    calc klDiv ρ₀ σ₀
      _ = klDiv ((ρ₀.map e).map e.symm) ((σ₀.map e).map e.symm) := by
          rw [Measure.map_map e.symm.measurable e.measurable,
            Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self,
            Measure.map_id, Measure.map_id]
      _ ≤ klDiv (ρ₀.map e) (σ₀.map e) := klDiv_map_le (ρ₀.map e) (σ₀.map e) e.symm.measurable
  let ξ : Kernel ℝ (X × ℕ) := Kernel.mk (fun u ↦ ν_X.map fun x ↦ (x, f_E (x, u))) (by
    refine Measure.measurable_measure.mpr fun s hs ↦ ?_
    have h_eq : (fun u ↦ ν_X.map (fun x ↦ (x, f_E (x, u))) s) =
        fun u ↦ ∑ x : X, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, f_E (x, u)) * ν_X {x} := by
      ext u
      have hfx : Measurable fun x : X ↦ (x, f_E (x, u)) :=
        measurable_id.prodMk (hf.comp (measurable_id.prodMk measurable_const))
      rw [Measure.map_apply hfx hs, ← lintegral_indicator_one (hfx hs), lintegral_fintype]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [Set.indicator_apply, Set.indicator_apply]; simp
    rw [h_eq]
    exact Finset.measurable_sum Finset.univ fun x _ ↦ ((measurable_one.indicator hs).comp
      (measurable_const.prodMk (hf.comp (measurable_const.prodMk measurable_id)))).mul_const _)
  let κ_det : Kernel ℝ ℕ := ξ.map Prod.snd
  have : IsMarkovKernel ξ := ⟨fun u ↦ by
    change IsProbabilityMeasure (ν_X.map fun x ↦ (x, f_E (x, u)))
    exact (Measure.isProbabilityMeasure_map_iff (measurable_id.prodMk
      (hf.comp (measurable_id.prodMk measurable_const))).aemeasurable).mpr inferInstance⟩
  have : IsMarkovKernel κ_det := ⟨fun u ↦ by
    dsimp [κ_det]; rw [Kernel.map_apply _ measurable_snd]
    exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance⟩
  have hUX_law : Prob.map (fun ω ↦ (U ω, X_v ω)) = μ_U.prod ν_X :=
    hIndep.symm.map_prod_eq_prod_map_map hU.aemeasurable hX.aemeasurable
  have hρ_comp : ρ₀.map e = μ_U ⊗ₘ ξ := by
    rw [Measure.map_map e.measurable (hX.prodMk (hK.prodMk hU)),
      show ⇑e ∘ (fun ω ↦ (X_v ω, (K ω, U ω))) = fun ω ↦ (U ω, (X_v ω, K ω)) from rfl]
    refine Measure.ext fun s hs ↦ ?_
    have hset_meas : MeasurableSet {p : ℝ × X | (p.1, (p.2, f_E (p.2, p.1))) ∈ s} :=
      hs.preimage (measurable_fst.prodMk (measurable_snd.prodMk
        (hf.comp (measurable_snd.prodMk measurable_fst))))
    rw [Measure.compProd_apply hs, Measure.map_apply (hU.prodMk (hX.prodMk hK)) hs,
      show (fun ω ↦ (U ω, (X_v ω, K ω))) ⁻¹' s =
        (fun ω ↦ (U ω, X_v ω)) ⁻¹' {p : ℝ × X | (p.1, (p.2, f_E (p.2, p.1))) ∈ s} from rfl,
      ← Measure.map_apply (hU.prodMk hX) hset_meas, hUX_law, Measure.prod_apply hset_meas]
    refine lintegral_congr fun u ↦ ?_
    have hfx : Measurable fun x : X ↦ (x, f_E (x, u)) :=
      measurable_id.prodMk (hf.comp (measurable_id.prodMk measurable_const))
    exact (Measure.map_apply hfx (hs.preimage measurable_prodMk_left)).symm
  have hUK_comp : Prob.map (fun ω ↦ (U ω, K ω)) = μ_U ⊗ₘ κ_det := by
    refine Measure.ext fun s hs ↦ ?_
    have hset_meas : MeasurableSet {p : ℝ × X | (p.1, f_E (p.2, p.1)) ∈ s} :=
      hs.preimage (measurable_fst.prodMk (hf.comp (measurable_snd.prodMk measurable_fst)))
    rw [Measure.compProd_apply hs, Measure.map_apply (hU.prodMk hK) hs,
      show (fun ω ↦ (U ω, K ω)) ⁻¹' s =
        (fun ω ↦ (U ω, X_v ω)) ⁻¹' {p : ℝ × X | (p.1, f_E (p.2, p.1)) ∈ s} from rfl,
      ← Measure.map_apply (hU.prodMk hX) hset_meas, hUX_law, Measure.prod_apply hset_meas]
    refine lintegral_congr fun u ↦ ?_
    have hfx : Measurable fun x : X ↦ (x, f_E (x, u)) :=
      measurable_id.prodMk (hf.comp (measurable_id.prodMk measurable_const))
    dsimp only [κ_det]; rw [Kernel.map_apply _ measurable_snd]
    change ν_X (Prod.mk u ⁻¹' {p : ℝ × X | (p.1, f_E (p.2, p.1)) ∈ s}) =
      ((ν_X.map fun x ↦ (x, f_E (x, u))).map Prod.snd) (Prod.mk u ⁻¹' s)
    rw [Measure.map_map measurable_snd hfx]
    exact (Measure.map_apply (hf.comp (measurable_id.prodMk measurable_const))
      (hs.preimage (measurable_const.prodMk measurable_id))).symm
  have hcond_ae : condDistrib K U Prob =ᵐ[μ_U] κ_det :=
    condDistrib_ae_eq_of_measure_eq_compProd hU.aemeasurable hK.aemeasurable hUK_comp
  have hσ_comp : σ₀.map e = μ_U ⊗ₘ (Kernel.const ℝ ν_X ×ₖ κ_det) := by
    have hKU_swap : Prob.map (fun ω ↦ (K ω, U ω)) = (μ_U ⊗ₘ κ_det).map Prod.swap := by
      rw [← hUK_comp, Measure.map_map measurable_swap (hU.prodMk hK)]; rfl
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.compProd_apply hs, Measure.map_apply e.measurable hs,
      Measure.prod_apply (e.measurable hs)]
    have h_lhs : ∫⁻ x, (Prob.map fun ω ↦ (K ω, U ω)) (Prod.mk x ⁻¹' (e ⁻¹' s)) ∂ν_X =
        ∑ x : X, ν_X {x} * ∫⁻ u, κ_det u {k | (u, (x, k)) ∈ s} ∂μ_U := by
      rw [lintegral_fintype]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hm_pre : MeasurableSet (Prod.mk x ⁻¹' (e ⁻¹' s)) :=
        (e.measurable hs).preimage measurable_prodMk_left
      rw [mul_comm, hKU_swap, Measure.map_apply measurable_swap hm_pre,
        Measure.compProd_apply (measurable_swap hm_pre)]; congr 1
    have h_rhs : ∫⁻ u, (Kernel.const ℝ ν_X ×ₖ κ_det) u (Prod.mk u ⁻¹' s) ∂μ_U =
        ∑ x : X, ν_X {x} * ∫⁻ u, κ_det u {k | (u, (x, k)) ∈ s} ∂μ_U := by
      have hm_u : ∀ x : X, Measurable fun u ↦ κ_det u {k | (u, (x, k)) ∈ s} := fun x ↦
        Kernel.measurable_kernel_prodMk_left (hs.preimage
          (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
      calc ∫⁻ u, (Kernel.const ℝ ν_X ×ₖ κ_det) u (Prod.mk u ⁻¹' s) ∂μ_U
        _ = ∫⁻ u, ∑ x : X, ν_X {x} * κ_det u {k | (u, (x, k)) ∈ s} ∂μ_U := by
            refine lintegral_congr fun u ↦ ?_
            rw [Kernel.prod_apply, Kernel.const_apply, Measure.prod_apply
              (hs.preimage measurable_prodMk_left), lintegral_fintype]
            refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [mul_comm]; rfl
        _ = ∑ x : X, ν_X {x} * ∫⁻ u, κ_det u {k | (u, (x, k)) ∈ s} ∂μ_U := by
            rw [lintegral_finsetSum _ fun x _ ↦ (hm_u x).const_mul _]
            exact Finset.sum_congr rfl fun x _ ↦ lintegral_const_mul _ (hm_u x)
    exact h_lhs.trans h_rhs.symm
  rw [hmi_eq, hρ_comp, hσ_comp, TauCeti.klDiv_compProd_right, condEntropyCountableENN_def]
  refine (lintegral_congr_ae ?_).le
  filter_upwards [hcond_ae] with u hu
  rw [Kernel.prod_apply, Kernel.const_apply, hu]
  have hξu : ξ u = ν_X.map fun x ↦ (x, f_E (x, u)) := rfl
  have hκu : κ_det u = ν_X.map fun x ↦ f_E (x, u) := by
    have hfx : Measurable fun x : X ↦ (x, f_E (x, u)) :=
      measurable_id.prodMk (hf.comp (measurable_id.prodMk measurable_const))
    dsimp [κ_det]; rw [Kernel.map_apply _ measurable_snd, hξu, Measure.map_map measurable_snd hfx]
    rfl
  rw [hξu, hκu, klDiv_factor_eq_shannonEntropy]
/-- Pushing `(PMF.pi p).toMeasure` yields `Measure.pi fun i ↦ (p i).toMeasure`. -/
theorem toMeasure_pmf_pi {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Finite (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)] (p : ∀ i, PMF (α i)) :
    (PMF.pi p).toMeasure = Measure.pi fun i ↦ (p i).toMeasure := by
  refine Measure.ext_of_singleton fun f ↦ ?_
  rw [(PMF.pi p).toMeasure_apply_singleton f (measurableSet_singleton f), PMF.pi_apply,
    show ({f} : Set (∀ i, α i)) = Set.univ.pi fun i ↦ {f i} by ext g; simp [funext_iff],
    Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦
    ((p i).toMeasure_apply_singleton (f i) (measurableSet_singleton (f i))).symm
private lemma shannonEntropyReal_measure_pi {n : ℕ} {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Fin n → Measure X) [∀ i, IsProbabilityMeasure (μ i)] :
    shannonEntropyReal (Measure.pi μ) = ∑ i : Fin n, shannonEntropyReal (μ i) := by
  induction n with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.sum_empty, shannonEntropyReal_def, Finset.univ_unique,
      Finset.sum_singleton, show ({default} : Set (Fin 0 → X)) = Set.univ by
        ext f; simp [Subsingleton.elim f default], probReal_univ, Real.negMulLog_one]
  | succ m ih =>
    let e : (Fin (m + 1) → X) ≃ᵐ X × (Fin m → X) :=
      ⟨(Fin.snocEquiv (fun _ ↦ X)).symm, Measurable.of_discrete, Measurable.of_discrete⟩
    have hmap : (Measure.pi μ).map e =
        (μ (Fin.last m)).prod (Measure.pi fun j : Fin m ↦ μ j.castSucc) := by
      refine Measure.ext_of_singleton fun ⟨x, g⟩ ↦ ?_
      have hsing1 : e ⁻¹' {(x, g)} = Set.univ.pi fun i : Fin (m + 1) ↦ {Fin.snoc g x i} := by
        ext f; simp [e, Fin.snocEquiv, funext_iff, Fin.forall_fin_succ', Fin.init_def, and_comm]
      have hsing2 : ({g} : Set (Fin m → X)) = Set.univ.pi fun j : Fin m ↦ {g j} := by
        ext f; simp [funext_iff]
      rw [Measure.map_apply e.measurable (measurableSet_singleton _), hsing1, Measure.pi_pi,
        ← Set.singleton_prod_singleton, Measure.prod_prod, hsing2, Measure.pi_pi,
        Fin.prod_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last, mul_comm]
    rw [← shannonEntropyReal_map_equiv e (Measure.pi μ), hmap,
      shannonEntropyReal_eq_snd_add_condEntropyReal, Measure.snd_prod, condEntropyReal_prod,
      ih (fun j ↦ μ j.castSucc), Fin.sum_univ_castSucc, add_comm]
private lemma condEntropyRVReal_pi_le_sum {Ω X Z : Type*} [MeasurableSpace Ω] [Fintype X]
    [Fintype Z] [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {n : ℕ} (U : Fin n → Ω → X) (W : Ω → Z) (Prob : Measure Ω)
    [IsProbabilityMeasure Prob] (hU : ∀ i, Measurable (U i)) (hW : Measurable W) :
    condEntropyRVReal (fun ω (i : Fin n) ↦ U i ω) W Prob ≤
      ∑ i : Fin n, condEntropyRVReal (U i) W Prob := by
  induction n with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    have hle := condEntropyRVReal_le_shannonEntropyRVReal (P := Prob)
      (Measurable.of_eval fun i ↦ hU i).aemeasurable hW.aemeasurable
    have h0 : shannonEntropyRVReal (fun ω (i : Fin 0) ↦ U i ω) Prob = 0 := by
      rw [shannonEntropyRVReal_def, shannonEntropyReal_def, Finset.univ_unique,
        Finset.sum_singleton, show ({default} : Set (Fin 0 → X)) = Set.univ by
          ext f; simp [Subsingleton.elim f default], probReal_univ, Real.negMulLog_one]
    linarith
  | succ m ih =>
    let e : (Fin (m + 1) → X) ≃ᵐ X × (Fin m → X) :=
      ⟨(Fin.snocEquiv (fun _ ↦ X)).symm, Measurable.of_discrete, Measurable.of_discrete⟩
    have hm_all : Measurable (fun ω (i : Fin (m + 1)) ↦ U i ω) :=
      Measurable.of_eval fun i ↦ hU i
    have hm_init : Measurable (fun ω (j : Fin m) ↦ U j.castSucc ω) :=
      Measurable.of_eval fun j ↦ hU j.castSucc
    have he_eq : condEntropyRVReal (fun ω (i : Fin (m + 1)) ↦ U i ω) W Prob =
        condEntropyRVReal (fun ω ↦ (U (Fin.last m) ω, fun j : Fin m ↦ U j.castSucc ω)) W Prob := by
      rw [show (fun ω ↦ (U (Fin.last m) ω, fun j : Fin m ↦ U j.castSucc ω)) =
          e ∘ fun ω (i : Fin (m + 1)) ↦ U i ω by
        funext ω; ext1 <;> [rfl; (funext j; rfl)]]
      exact (condEntropyRVReal_comp_equiv_left e hm_all.aemeasurable hW.aemeasurable).symm
    rw [he_eq, condEntropyRVReal_prod_left (hU (Fin.last m)).aemeasurable
      hm_init.aemeasurable hW.aemeasurable, Fin.sum_univ_castSucc]
    have h1 := ih (fun j ↦ U j.castSucc) (fun j ↦ hU j.castSucc)
    have h2 : condEntropyRVReal (U (Fin.last m))
        (fun ω ↦ ((fun j : Fin m ↦ U j.castSucc ω), W ω)) Prob ≤
        condEntropyRVReal (U (Fin.last m)) W Prob := by
      rw [show W = Prod.snd ∘ fun ω ↦ ((fun j : Fin m ↦ U j.castSucc ω), W ω) from rfl]
      exact condEntropyRVReal_le_comp_right (hU (Fin.last m)).aemeasurable
        (hm_init.prodMk hW).aemeasurable measurable_snd
    linarith
/-- **Coordinate superadditivity** of mutual information for i.i.d. product sources `X_n`. -/
theorem sum_mutualInfoRV_le_of_pi {Ω : Type*} [MeasurableSpace Ω] {X : Type*} [Finite X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {n : ℕ} {p_X : PMF X}
    {X_n Y_n : Ω → (Fin n → X)} {Prob : Measure Ω} [IsProbabilityMeasure Prob]
    (hX : Measurable X_n) (hY : Measurable Y_n)
    (hLaw : Prob.map X_n = (PMF.pi (fun _ ↦ p_X)).toMeasure) :
    ∑ i : Fin n, mutualInfoRV (fun ω ↦ X_n ω i) (fun ω ↦ Y_n ω i) Prob ≤
      mutualInfoRV X_n Y_n Prob := by
  let _ : Fintype X := Fintype.ofFinite X
  have hLHS_ne : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      mutualInfoRV (fun ω ↦ X_n ω i) (fun ω ↦ Y_n ω i) Prob ≠ ⊤ := fun i _ ↦
    mutualInfoRV_ne_top_of_fintype _ _ _
  have hRHS_ne : mutualInfoRV X_n Y_n Prob ≠ ⊤ := mutualInfoRV_ne_top_of_fintype _ _ _
  rw [← ENNReal.ofReal_toReal (ENNReal.sum_ne_top.mpr hLHS_ne),
    ← ENNReal.ofReal_toReal hRHS_ne, ENNReal.toReal_sum hLHS_ne]
  refine ENNReal.ofReal_le_ofReal ?_
  have hX_ent : shannonEntropyRVReal X_n Prob =
      ∑ i : Fin n, shannonEntropyRVReal (fun ω ↦ X_n ω i) Prob := by
    rw [shannonEntropyRVReal_def, hLaw, toMeasure_pmf_pi, shannonEntropyReal_measure_pi]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [shannonEntropyRVReal_def, show (fun ω ↦ X_n ω i) = Function.eval i ∘ X_n from rfl,
      ← Measure.map_map (measurable_pi_apply i) hX, hLaw, toMeasure_pmf_pi,
      (measurePreserving_eval (fun _ : Fin n ↦ p_X.toMeasure) i).map_eq]
  have hcond_le : condEntropyRVReal X_n Y_n Prob ≤
      ∑ i : Fin n, condEntropyRVReal (fun ω ↦ X_n ω i) (fun ω ↦ Y_n ω i) Prob := by
    refine (condEntropyRVReal_pi_le_sum (fun i ω ↦ X_n ω i) Y_n Prob
      (fun i ↦ (measurable_pi_apply i).comp hX) hY).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [show (fun ω ↦ Y_n ω i) = Function.eval i ∘ Y_n from rfl]
    exact condEntropyRVReal_le_comp_right ((measurable_pi_apply i).comp hX).aemeasurable
      hY.aemeasurable (measurable_pi_apply i)
  have hterm_eq : ∀ i : Fin n,
      (mutualInfoRV (fun ω ↦ X_n ω i) (fun ω ↦ Y_n ω i) Prob).toReal =
        shannonEntropyRVReal (fun ω ↦ X_n ω i) Prob -
          condEntropyRVReal (fun ω ↦ X_n ω i) (fun ω ↦ Y_n ω i) Prob := fun i ↦
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal (P := Prob)
      ((measurable_pi_apply i).comp hX).aemeasurable
      ((measurable_pi_apply i).comp hY).aemeasurable
  simp_rw [hterm_eq, Finset.sum_sub_distrib, ← hX_ent]
  linarith [toReal_mutualInfoRV_eq_sub_condEntropyRVReal (P := Prob)
    hX.aemeasurable hY.aemeasurable]
end ConverseHelpers

end Papers.arxiv_2408_15015
end
